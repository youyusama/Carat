#!/usr/bin/env python3
"""Exact multi-source EMM regression and finite-array scalarization differential test.

No SMT solver is used. The reference expands each small array to scalar cells
and runs the existing bit-level BMC, with package resizing disabled.
All generated models/witnesses live in a temporary directory.
"""

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile


class IR:
    def __init__(self):
        self.lines = []
        self.sorts = {}

    def emit(self, text):
        node = len(self.lines) + 1
        self.lines.append(f"{node} {text}")
        return node

    def bv(self, width):
        key = ("bv", width)
        if key not in self.sorts:
            self.sorts[key] = self.emit(f"sort bitvec {width}")
        return self.sorts[key]

    def array(self, index, width):
        key = ("array", index, width)
        if key not in self.sorts:
            i, v = self.bv(index), self.bv(width)
            self.sorts[key] = self.emit(f"sort array {i} {v}")
        return self.sorts[key]


@dataclass
class Expr:
    native: int
    flat: object
    width: int
    index: object = None


class Model:
    def __init__(self, flatten=True):
        self.native, self.flat = IR(), IR()
        self.flatten = flatten

    def const(self, width, value):
        bits = format(value % (1 << width), f"0{width}b")
        return Expr(self.native.emit(f"const {self.native.bv(width)} {bits}"),
                    self.flat.emit(f"const {self.flat.bv(width)} {bits}"), width)

    def variable(self, kind, width, index=None):
        sort = self.native.bv(width) if index is None else self.native.array(index, width)
        native = self.native.emit(f"{kind} {sort}")
        if index is None:
            flat = self.flat.emit(f"{kind} {self.flat.bv(width)}")
        elif self.flatten:
            flat = tuple(self.flat.emit(f"{kind} {self.flat.bv(width)}")
                         for _ in range(1 << index))
        else:
            flat = None
        return Expr(native, flat, width, index)

    def input(self, width, index=None):
        return self.variable("input", width, index)

    def state(self, width, index=None, init=None):
        result = self.variable("state", width, index)
        if init is not None:
            self.meta("init", result, init)
        return result

    def meta(self, tag, state, value):
        sort = (self.native.bv(state.width) if state.index is None else
                self.native.array(state.index, state.width))
        self.native.emit(f"{tag} {sort} {state.native} {value.native}")
        if state.index is None:
            self.flat.emit(f"{tag} {self.flat.bv(state.width)} {state.flat} {value.flat}")
        elif self.flatten:
            for i, cell in enumerate(state.flat):
                data = value.flat if value.index is None else value.flat[i]
                self.flat.emit(f"{tag} {self.flat.bv(state.width)} {cell} {data}")

    def op(self, tag, x, y=None):
        width = 1 if tag in ("eq", "neq", "ult") else x.width
        args = f"{x.native}" + (f" {y.native}" if y else "")
        if x.index is not None:
            assert tag in ("eq", "neq") and x.index == y.index and x.width == y.width
            native = self.native.emit(f"{tag} {self.native.bv(1)} {args}")
            if not self.flatten:
                flat = self.flat.emit(f"input {self.flat.bv(1)}")
            else:
                flat = self.flat.emit(f"one {self.flat.bv(1)}")
                for a, b in zip(x.flat, y.flat):
                    eq = self.flat.emit(f"eq {self.flat.bv(1)} {a} {b}")
                    flat = self.flat.emit(f"and {self.flat.bv(1)} {flat} {eq}")
                if tag == "neq":
                    flat = self.flat.emit(f"not {self.flat.bv(1)} {flat}")
            return Expr(native, flat, 1)
        fargs = f"{x.flat}" + (f" {y.flat}" if y else "")
        return Expr(self.native.emit(f"{tag} {self.native.bv(width)} {args}"),
                    self.flat.emit(f"{tag} {self.flat.bv(width)} {fargs}"), width)

    def ite(self, c, x, y):
        sort = self.native.bv(x.width) if x.index is None else self.native.array(x.index, x.width)
        native = self.native.emit(f"ite {sort} {c.native} {x.native} {y.native}")
        if x.index is None:
            flat = self.flat.emit(f"ite {self.flat.bv(x.width)} {c.flat} {x.flat} {y.flat}")
        elif self.flatten:
            flat = tuple(self.flat.emit(f"ite {self.flat.bv(x.width)} {c.flat} {a} {b}")
                         for a, b in zip(x.flat, y.flat))
        else:
            flat = None
        return Expr(native, flat, x.width, x.index)

    def flat_index_eq(self, address, value):
        c = self.flat.emit(f"const {self.flat.bv(address.width)} {value:0{address.width}b}")
        return self.flat.emit(f"eq {self.flat.bv(1)} {address.flat} {c}")

    def read(self, array, address):
        native = self.native.emit(f"read {self.native.bv(array.width)} {array.native} {address.native}")
        if self.flatten:
            flat = array.flat[-1]
            for i in reversed(range(len(array.flat) - 1)):
                hit = self.flat_index_eq(address, i)
                flat = self.flat.emit(f"ite {self.flat.bv(array.width)} {hit} {array.flat[i]} {flat}")
        else:
            flat = self.flat.emit(f"input {self.flat.bv(array.width)}")
        return Expr(native, flat, array.width)

    def write(self, array, address, value):
        native = self.native.emit(f"write {self.native.array(array.index, array.width)} "
                                  f"{array.native} {address.native} {value.native}")
        flat = None
        if self.flatten:
            flat = tuple(self.flat.emit(f"ite {self.flat.bv(array.width)} "
                                       f"{self.flat_index_eq(address, i)} {value.flat} {cell}")
                         for i, cell in enumerate(array.flat))
        return Expr(native, flat, array.width, array.index)

    def constraint(self, c):
        self.native.emit(f"constraint {c.native}")
        self.flat.emit(f"constraint {c.flat}")

    def bad(self, c):
        self.native.emit(f"bad {c.native}")
        self.flat.emit(f"bad {c.flat}")

    def ready(self):
        zero, one = self.const(1, 0), self.const(1, 1)
        flag = self.state(1, init=zero)
        self.meta("next", flag, one)
        return flag


def directed_cases():
    cases = []

    # The equality-free route now uses the same unroller. Exceed its former
    # depth budget and exercise iterative read-over-write forwarding as well.
    m = Model(); z = m.const(1, 0); o = m.const(1, 1); a = m.input(1, 1)
    for _ in range(1200):
        a = m.write(a, z, o)
    m.bad(m.op("neq", m.read(a, z), o))
    cases.append(("deep_unified_unrolling", m, 0, "Unknown"))

    # Concrete replay uses SourceIR, so even COI-discarded free choices must be
    # explicitly restored. Computed dead states must still obey init/next.
    m = Model(); z = m.const(2, 0); o = m.const(2, 1)
    unused_input = m.input(2, 2); unused_scalar = m.input(2)
    unused_free = m.state(2, 2); unused_free_scalar = m.state(2)
    unused_initialized = m.state(2, 2, m.write(unused_free, z, o))
    m.meta("next", unused_initialized, unused_input)
    unused_derived_scalar = m.state(2, init=unused_free_scalar)
    m.meta("next", unused_derived_scalar, unused_scalar)
    m.bad(m.ready())
    cases.append(("replay_restores_coi_choices", m, 1, "Unsafe"))

    m = Model(); u = m.input(3, 2); a = m.input(2); b = m.input(2)
    m.constraint(m.op("eq", a, b))
    m.bad(m.op("neq", m.read(u, a), m.read(u, b)))
    cases.append(("input_same_address", m, 2, "Unknown"))

    m = Model(); u = m.input(3, 2); v = m.input(3, 2); a = m.input(2)
    m.bad(m.op("neq", m.read(u, a), m.read(v, a)))
    cases.append(("distinct_roots", m, 0, "Unsafe"))

    for same_address in (True, False):
        m = Model(); u = m.input(3, 2); a = m.input(2); r = m.state(2)
        snapshot = m.state(3, 2); value = m.state(3); ready = m.ready()
        m.meta("next", snapshot, u); m.meta("next", r, a)
        m.meta("next", value, m.read(u, a))
        query = r if same_address else a
        m.bad(m.op("and", ready, m.op("neq", m.read(snapshot, query), value)))
        cases.append(("saved_input_same" if same_address else "query_address_time",
                      m, 3, "Unknown" if same_address else "Unsafe"))

    m = Model(); u = m.input(2, 2); z = m.const(2, 0); a = m.state(2, 2)
    m.meta("next", a, u); ready = m.ready()
    m.bad(m.op("and", ready, m.op("neq", m.read(a, z), m.read(u, z))))
    cases.append(("input_changes_each_frame", m, 2, "Unsafe"))

    m = Model(); z = m.const(2, 0); o = m.const(2, 1)
    a = m.state(2, 2, z); b = m.state(2, 2, o)
    m.meta("next", a, b); m.meta("next", b, a)
    m.bad(m.op("eq", m.read(a, z), m.read(b, z)))
    cases.append(("synchronous_swap", m, 4, "Unknown"))

    m = Model(); a = m.input(3, 2); b = m.input(3, 2)
    c = m.input(1); i = m.input(2); d = m.input(3)
    choice = m.ite(c, m.write(a, i, d), b)
    m.bad(m.op("neq", m.read(choice, i), m.ite(c, d, m.read(b, i))))
    cases.append(("cross_source_ite", m, 2, "Unknown"))

    m = Model(); a = m.input(3, 2); i = m.input(2); j = m.input(2)
    x = m.input(3); y = m.input(3)
    m.bad(m.op("neq", m.read(m.write(m.write(a, i, x), i, y), i), y))
    cases.append(("last_write_wins", m, 2, "Unknown"))

    m = Model(); a = m.input(3, 2); i = m.input(2); j = m.input(2); x = m.input(3)
    m.constraint(m.op("neq", i, j))
    m.bad(m.op("neq", m.read(m.write(a, i, x), j), m.read(a, j)))
    cases.append(("write_miss", m, 2, "Unknown"))

    m = Model(); z = m.const(2, 0); o = m.const(2, 1)
    a = m.state(2, 2); seed = m.write(a, z, o); b = m.state(2, 2, seed)
    m.meta("next", a, a); m.meta("next", b, b)
    m.bad(m.op("neq", m.read(b, z), o))
    cases.append(("array_expression_init", m, 3, "Unknown"))

    m = Model(); z = m.const(2, 0); o = m.const(2, 1)
    a = m.state(2, 2); m.meta("next", a, a)
    seed = m.write(a, z, o); b = m.state(2, 2, seed)
    m.meta("next", b, b)
    m.bad(m.op("neq", m.read(b, o), z))
    cases.append(("array_init_root_witness", m, 0, "Unsafe"))

    m = Model(); z = m.const(2, 0); a = m.state(2, 2, z); ready = m.ready()
    m.bad(m.op("and", ready, m.op("neq", m.read(a, z), z)))
    cases.append(("array_state_without_next", m, 2, "Unsafe"))

    m = Model(); u = m.input(2, 2); z = m.const(2, 0); r = m.read(u, z)
    m.constraint(m.op("eq", r, z)); m.bad(m.op("neq", r, z))
    cases.append(("last_frame_constraint", m, 0, "Unknown"))

    m = Model(); u = m.input(2, 2); z = m.const(2, 0); ready = m.ready()
    m.constraint(m.op("not", ready)); m.bad(m.op("neq", m.read(u, z), z))
    cases.append(("nonextendible_bad_prefix", m, 3, "Unsafe"))

    # Read-dependent addresses, data and array choices exercise the work queue.
    m = Model(); u = m.input(2, 2); v = m.input(2, 2); i = m.input(2)
    a = m.read(u, i); data = m.read(v, a)
    c = m.op("eq", data, i)
    w = m.ite(c, m.write(u, a, data), v)
    m.bad(m.op("neq", m.read(w, a), m.ite(c, data, m.read(v, a))))
    cases.append(("dependent_reads", m, 2, "Unknown"))

    # A shadowed initial-memory candidate carries the final RD value, which
    # must not constrain the root or enter its recovered concrete contents.
    m = Model(); u = m.input(2, 2); i = m.input(2); j = m.input(2)
    z = m.const(2, 0); o = m.const(2, 1)
    m.constraint(m.op("eq", i, j))
    m.constraint(m.op("eq", m.read(u, j), z))
    m.bad(m.op("eq", m.read(m.write(u, i, o), j), o))
    cases.append(("emm_shadowed_root_sat", m, 0, "Unsafe"))

    # Likewise, the root of an inactive array-ite branch may have a different
    # value from RD. Only the selected root observes that read's data.
    m = Model(); u = m.input(2, 2); v = m.input(2, 2); i = m.input(2); c = m.input(1)
    z = m.const(2, 0); o = m.const(2, 1)
    m.constraint(c); m.constraint(m.op("eq", m.read(v, i), o))
    m.bad(m.op("eq", m.read(m.ite(c, u, v), i), z))
    cases.append(("emm_inactive_root_sat", m, 0, "Unsafe"))

    # A common older write must be considered after both newer branches, with
    # all aliasing patterns allowed by the symbolic addresses.
    m = Model(); u = m.input(2, 2); a = m.input(2)
    i = m.input(2); j = m.input(2); k = m.input(2)
    x = m.input(2); y = m.input(2); z = m.input(2); c = m.input(1)
    base = m.write(u, i, x)
    choice = m.ite(c, m.write(base, j, y), m.write(base, k, z))
    old = m.ite(m.op("eq", a, i), x, m.read(u, a))
    expected = m.ite(c, m.ite(m.op("eq", a, j), y, old),
                       m.ite(m.op("eq", a, k), z, old))
    m.bad(m.op("neq", m.read(choice, a), expected))
    cases.append(("emm_shared_older_write", m, 1, "Unknown"))

    # The same write is reachable through two paths. Neither path may be lost
    # when merging its write enable, and it must remain one source candidate.
    m = Model(); u = m.input(2, 2); a = m.input(2); i = m.input(2); j = m.input(2)
    x = m.input(2); y = m.input(2); c = m.input(1); d = m.input(1)
    shared = m.write(u, i, x); other = m.write(u, j, y)
    choice = m.ite(d, shared, m.ite(c, shared, other))
    initial = m.read(u, a)
    expected = m.ite(m.op("or", c, d), m.ite(m.op("eq", a, i), x, initial),
                    m.ite(m.op("eq", a, j), y, initial))
    m.bad(m.op("neq", m.read(choice, a), expected))
    cases.append(("emm_merged_write_enable", m, 1, "Unknown"))

    m = Model(); u = m.input(2, 2); a = m.input(2); i = m.input(2); j = m.input(2)
    x = m.input(2); y = m.input(2); enable = m.input(1)
    old = m.write(u, i, x)
    updated = m.ite(enable, m.write(old, j, y), old)
    expected = m.ite(m.op("and", enable, m.op("eq", a, j)), y,
                    m.ite(m.op("eq", a, i), x, m.read(u, a)))
    m.bad(m.op("neq", m.read(updated, a), expected))
    cases.append(("emm_write_enable_priority", m, 1, "Unknown"))

    # A diamond is shared, not recursively copied once per syntactic path.
    m = Model(flatten=False); z = m.const(8, 0)
    a = m.state(8, 32, z); b = m.state(8, 32, z)
    c = m.input(1); i = m.input(32)
    m.meta("next", a, m.ite(c, a, b))
    m.meta("next", b, m.ite(c, b, a))
    m.bad(m.op("neq", m.read(a, i), z))
    cases.append(("shared_copy_diamond", m, 24, "Unknown"))

    for width in (32, 80):
        m = Model(flatten=False); u = m.input(80, width); v = m.input(80, width)
        i = m.input(width); d = m.input(80); c = m.input(1)
        w = m.ite(c, m.write(u, i, d), v)
        m.bad(m.op("neq", m.read(w, i), m.ite(c, d, m.read(v, i))))
        cases.append((f"wide_safe_{width}", m, 2, "Unknown"))
        m = Model(flatten=False); u = m.input(80, width); i = m.input(width)
        z = m.const(80, 0); m.bad(m.op("neq", m.read(u, i), z))
        cases.append((f"wide_witness_{width}", m, 0, "Unsafe"))
    return cases


def random_case(seed):
    rng = random.Random(seed)
    m = Model(); z = m.const(2, 0); o = m.const(2, 1)
    a = m.state(2, 2); b = m.state(2, 2, m.write(a, z, o))
    u = m.input(2, 2); v = m.input(2, 2)
    i = m.input(2); j = m.input(2); d = m.input(2); c = m.input(1)
    arrays, values = [a, b, u, v], [i, j, d, z, o]
    for _ in range(10):
        array = rng.choice(arrays)
        if rng.randrange(2):
            array = m.write(array, rng.choice(values), rng.choice(values))
        else:
            array = m.ite(c, array, rng.choice(arrays))
        arrays.append(array)
        values.append(m.read(array, rng.choice(values)))
    m.meta("next", a, rng.choice(arrays)); m.meta("next", b, rng.choice(arrays))
    if seed % 3 == 0:
        m.constraint(m.op("eq", i, j))
    ready1 = m.ready(); false = m.const(1, 0)
    ready2 = m.state(1, init=false); m.meta("next", ready2, ready1)
    if seed % 2 == 0:
        array, address, value = rng.choice(arrays), rng.choice(values), rng.choice(values)
        if seed % 4 == 0:
            # Nontrivial root congruence, not just a direct store hit.
            m.constraint(m.op("eq", i, j))
            bad = m.op("neq", m.read(array, i), m.read(array, j))
        else:
            bad = m.op("neq", m.read(m.write(array, address, value), address), value)
        m.bad(m.op("and", ready2, bad))
        expected = "Unknown"
    else:
        m.bad(m.op("and", ready2, m.op("neq", m.read(a, i), m.read(b, j))))
        expected = None
    return f"random_{seed}", m, 3, expected


def equality_cases():
    cases = []
    # Same-sort components must have independent contents and backgrounds.
    # Full coverage in one component must not force an outside-domain witness,
    # and partial coverage in another must still check its remaining cells.
    for partial_equal in (False, True):
        m = Model(); z = m.const(1, 0); o = m.const(1, 1)
        a, b, c, d = [m.state(1, 1, v) for v in (z, o, z, o)]
        m.constraint(m.op("eq", m.write(m.write(a, z, o), o, o), b))
        partial = m.op("eq", m.write(c, z, o), d)
        m.bad(partial if partial_equal else m.op("not", partial))
        cases.append((f"eq_independent_background_{partial_equal}", m, 0,
                      "Unknown" if partial_equal else "Unsafe"))

    # Equal literals can be shared even when their declarations/encodings differ.
    # Complemented literal references must retain their bit-vector meaning.
    for tag, value in (("constd", "0"), ("consth", "0"), ("zero", ""), ("ones", "")):
        m = Model(); z = m.const(2, 0); o = m.const(2, 1)
        a = m.state(2, 2, z); b = m.input(2, 2)
        raw = m.native.emit(f"{tag} {m.native.bv(2)}" + (f" {value}" if value else ""))
        alias = Expr(-raw if tag == "ones" else raw, z.flat, 2)
        written = m.write(a, z, o)
        m.constraint(m.op("eq", b, written))
        m.bad(m.op("neq", m.read(b, alias), o))
        cases.append((f"eq_literal_address_{tag}", m, 0, "Unknown"))

    m = Model(); a, b, c = [m.input(2, 2) for _ in range(3)]
    m.constraint(m.op("eq", a, b)); m.constraint(m.op("eq", b, c))
    m.bad(m.op("neq", a, c))
    cases.append(("eq_transitivity", m, 2, "Unknown"))

    m = Model(); a = m.input(2, 2); b = m.input(2, 2)
    m.bad(m.op("neq", m.op("eq", a, b), m.op("eq", b, a)))
    cases.append(("eq_symmetry", m, 1, "Unknown"))

    m = Model(); a = m.input(2, 2)
    m.bad(m.op("neq", a, a))
    cases.append(("eq_reflexivity", m, 1, "Unknown"))

    m = Model(); a = m.input(2, 2); b = m.input(2, 2)
    m.bad(m.op("neq", a, b))
    cases.append(("eq_free_disequality", m, 0, "Unsafe"))

    m = Model(); a = m.input(2, 2); b = m.input(2, 2); i = m.input(2); j = m.input(2)
    m.constraint(m.op("eq", a, b)); m.constraint(m.op("eq", i, j))
    m.bad(m.op("neq", m.read(a, i), m.read(b, j)))
    cases.append(("eq_read_congruence", m, 1, "Unknown"))

    m = Model(); a = m.input(2, 2); i = m.input(2); v = m.input(2)
    e = m.op("eq", m.write(a, i, v), a)
    m.bad(m.op("neq", e, m.op("eq", v, m.read(a, i))))
    cases.append(("eq_store_iff", m, 1, "Unknown"))

    for width in (1, 2, 32, 80):
        m = Model(flatten=width < 3); z = m.const(2, 0); o = m.const(2, 1)
        a = m.state(2, width, z); b = m.state(2, width, o); i = m.input(width)
        m.bad(m.op("eq", m.write(a, i, o), b))
        cases.append((f"eq_background_bv{width}", m, 0, "Unknown"))

    m = Model(); z = m.const(1, 0); o = m.const(1, 1)
    a = m.state(1, 1, z); b = m.state(1, 1, o)
    full = m.write(m.write(a, z, o), o, o)
    m.bad(m.op("eq", full, b))
    cases.append(("eq_full_domain", m, 0, "Unsafe"))

    # Equal total functions with different defaults: the union of exceptions,
    # not either individual map, covers the finite domain.
    m = Model(); z = m.const(1, 0); o = m.const(1, 1)
    a = m.state(1, 1, z); b = m.state(1, 1, o)
    m.bad(m.op("eq", m.write(a, z, o), m.write(b, o, z)))
    cases.append(("eq_exception_union_covers_domain", m, 0, "Unsafe"))

    # There are only four distinct arrays of type BV1 -> BV1.
    for count in (4, 5):
        m = Model(); arrays = [m.input(1, 1) for _ in range(count)]
        for i in range(count):
            for j in range(i): m.constraint(m.op("neq", arrays[i], arrays[j]))
        m.bad(m.const(1, 1))
        cases.append((f"eq_finite_array_cardinality_{count}", m, 0,
                      "Unsafe" if count == 4 else "Unknown"))

    m = Model(); z = m.const(1, 0); o = m.const(1, 1)
    a = m.state(1, 1, z); b = m.state(1, 1, o)
    i = m.input(1); j = m.input(1); m.constraint(m.op("eq", i, j))
    m.bad(m.op("eq", m.write(m.write(a, i, o), j, o), b))
    cases.append(("eq_aliased_writes_cover_branch", m, 0, "Unknown"))

    for width in (2, 80):
        m = Model(flatten=width == 2); o = m.const(2, 1)
        a = m.input(2, width); b = m.state(2, width, o)
        m.constraint(m.op("eq", a, b)); m.bad(m.const(1, 1))
        cases.append((f"eq_nonzero_input_default_bv{width}", m, 0, "Unsafe"))

    m = Model(); a = m.input(2, 2); b = m.state(2, 2); c = m.state(2, 2)
    m.meta("next", b, a); m.meta("next", c, a)
    m.bad(m.op("and", m.ready(), m.op("neq", b, c)))
    cases.append(("eq_copy", m, 3, "Unknown"))

    m = Model(); u = m.input(2, 2); a = m.state(2, 2)
    m.meta("next", a, u)
    m.bad(m.op("and", m.ready(), m.op("neq", a, u)))
    cases.append(("eq_input_time_identity", m, 2, "Unsafe"))

    m = Model(); z = m.const(2, 0)
    a = m.state(2, 2, z); b = m.state(2, 2, z)
    m.meta("next", b, b)
    m.bad(m.op("and", m.ready(), m.op("neq", a, b)))
    cases.append(("eq_missing_next_fresh_choice", m, 2, "Unsafe"))

    m = Model(); z = m.const(2, 0); i = m.state(2); v = m.state(2)
    a = m.state(2, 2, z); b = m.state(2, 2, m.write(a, i, v))
    m.bad(m.op("neq", b, m.write(a, i, v)))
    cases.append(("eq_array_expression_init", m, 0, "Unknown"))

    m = Model(); a = m.input(2, 2); b = m.input(2, 2); i = m.input(2)
    e = m.op("eq", a, b)
    c = m.ite(e, a, b); q = m.read(c, i)
    m.bad(m.op("and", e, m.op("neq", q, m.read(b, i))))
    cases.append(("eq_in_control", m, 1, "Unknown"))

    m = Model(); a = m.input(1, 1); b = m.input(1, 1)
    e = m.op("eq", a, b); c = m.write(a, e, e)
    m.bad(m.op("neq", m.op("eq", c, a), m.op("eq", e, m.read(a, e))))
    cases.append(("eq_in_address_and_data", m, 1, "Unknown"))

    # Root observations under overwritten / inactive expressions still have to
    # admit a joint interpretation with an equality on the root itself.
    m = Model(); a = m.input(2, 2); z = m.const(2, 0); o = m.const(2, 1)
    ones = m.state(2, 2, o); zeros = m.state(2, 2, z)
    m.constraint(m.op("eq", a, ones))
    m.constraint(m.op("eq", m.read(m.ite(m.const(1, 0), a, zeros), z), z))
    m.bad(m.op("eq", m.read(m.write(a, z, z), z), z))
    cases.append(("eq_hidden_root_completion", m, 0, "Unsafe"))

    m = Model(); z = m.const(2, 0); o = m.const(2, 1)
    a = m.state(2, 2, z); ones = m.state(2, 2, o); i = m.state(2, init=z)
    m.meta("next", a, m.write(a, i, o)); m.meta("next", i, m.op("add", i, o))
    m.meta("next", ones, ones); m.bad(m.op("eq", a, ones))
    cases.append(("eq_growing_graph_background", m, 4, "Unsafe"))

    m = Model(); a = m.state(2, 2); u = m.input(2, 2); i = m.input(2); v = m.input(2)
    m.constraint(m.op("eq", u, m.write(a, i, v))); m.meta("next", a, u)
    addr = m.state(2); data = m.state(2)
    m.meta("next", addr, i); m.meta("next", data, v)
    m.bad(m.op("and", m.ready(), m.op("neq", m.read(a, addr), data)))
    cases.append(("eq_relational_next", m, 3, "Unknown"))

    m = Model(); a = m.input(1, 1); b = m.input(1, 2)
    c = m.input(2, 1)
    m.bad(m.op("or", m.op("neq", a, a),
                   m.op("or", m.op("neq", b, b), m.op("neq", c, c))))
    cases.append(("eq_multiple_sorts", m, 1, "Unknown"))
    return cases


def random_equality_case(seed):
    rng = random.Random(seed + 9173)
    m = Model(); z = m.const(2, 0); o = m.const(2, 1)
    a = m.state(2, 2, z if seed % 2 else None)
    b = m.state(2, 2, o if seed % 3 else None)
    arrays = [a, b, m.input(2, 2), m.input(2, 2)]
    i, j, v = m.input(2), m.input(2), m.input(2)
    conditions = [m.input(1)]
    for _ in range(4):
        x, y = rng.choice(arrays), rng.choice(arrays)
        conditions.append(m.op(rng.choice(("eq", "neq")), x, y))
        arrays.append(m.ite(rng.choice(conditions), m.write(x, rng.choice([i, j]), v), y))
    m.meta("next", a, rng.choice(arrays)); m.meta("next", b, rng.choice(arrays))
    if seed % 3 == 0: m.constraint(rng.choice(conditions))
    p = m.op(rng.choice(("eq", "neq")), rng.choice(arrays), rng.choice(arrays))
    m.bad(m.op("and", m.ready(), p))
    return f"random_equality_{seed}", m, 2, None


def run(command, env, timeout):
    p = subprocess.run([str(x) for x in command], text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       env=env, timeout=timeout)
    if p.returncode or "runtime error:" in p.stdout or "ERROR: AddressSanitizer" in p.stdout:
        raise AssertionError(f"command failed ({p.returncode}): {command}\n{p.stdout}")
    return p.stdout


def verdict(output):
    lines = output.strip().splitlines()
    if not lines or lines[-1] not in ("Safe", "Unsafe", "Unknown"):
        raise AssertionError(f"missing final result:\n{output}")
    return lines[-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    root = Path(__file__).resolve().parents[1]
    parser.add_argument("--binary", type=Path, default=root / "build/carat")
    parser.add_argument("--reference-binary", type=Path,
                        help="Use a separate binary for the scalar reference (e.g. sanitizer testing)")
    parser.add_argument("--memory-only", action="store_true",
                        help="Skip legacy CEGAR checks (useful for focused sanitizer runs)")
    parser.add_argument("--btorsim", type=Path,
                        help="Optionally export and additionally check witnesses with this btorsim")
    parser.add_argument("--random", type=int, default=40)
    parser.add_argument("--steps", type=int, nargs="+", default=[1, 2, 8],
                        help="Compare these positive batch sizes against scalar BMC")
    parser.add_argument("--timeout", type=int, default=30)
    args = parser.parse_args()
    if any(step <= 0 for step in args.steps):
        parser.error("--steps must be positive")
    reference_binary = args.reference_binary or args.binary
    env = os.environ.copy()
    env["LD_LIBRARY_PATH"] = str(root / "deps/btor2tools/build/lib") + ":" + env.get("LD_LIBRARY_PATH", "")
    cases = (directed_cases() + equality_cases() +
             [random_case(i) for i in range(args.random)] +
             [random_equality_case(i) for i in range(args.random)])
    checked, witnesses, external_replays = 0, 0, 0
    with tempfile.TemporaryDirectory(prefix="carat-emm-test-") as tmp:
        tmp = Path(tmp)
        for name, model, bound, expected in cases:
            native = tmp / f"{name}.btor2"
            native.write_text("\n".join(model.native.lines) + "\n")
            reference = None
            if model.flatten:
                flat = tmp / f"{name}_flat.btor2"
                flat.write_text("\n".join(model.flat.lines) + "\n")
                reference = run([reference_binary, "-a", "bmc", "-s", "minicore",
                                 "--wl-no-package-resize", "-k", bound, flat], env, args.timeout)
            for step in dict.fromkeys(args.steps):
                for no_coi in (False, True):
                    command = [args.binary, "-a", "wlbmc", "-k", bound, "--step", step, "-v", 1]
                    if args.btorsim:
                        command.extend(["-w", tmp])
                    if no_coi:
                        command.append("--wl-no-coi")
                    output = run(command + [native], env, args.timeout)
                    if "incomplete:" in output:
                        raise AssertionError(f"{name}: incomplete exact query\n{output}")
                    actual = verdict(output)
                    if expected and actual != expected:
                        raise AssertionError(f"{name}: expected {expected}, got {actual}\n{output}")
                    if actual == "Unknown" and f"through bound {bound}" not in output:
                        raise AssertionError(f"{name}: missing completed-prefix report")
                    if name == "shared_copy_diamond":
                        sizes = [int(n) for n in re.findall(r"(\d+) array DAG nodes", output)]
                        assert sizes and max(sizes) <= 2 * (bound + 1)
                    if actual == "Unsafe":
                        assert "concrete replay confirmed at depth" in output, output
                        if args.btorsim:
                            witness = tmp / (native.name + ".cexb")
                            run([args.btorsim, "-c", native, witness], env, args.timeout)
                            external_replays += 1
                        witnesses += 1
                    if reference is not None and verdict(reference) != actual:
                        raise AssertionError(f"{name} step={step}: EMM/reference disagree\n{output}\n{reference}")
                    checked += 1
            print(f"PASS {name}", flush=True)

        # Batch scheduling is observable at the CLI, including a final partial
        # interval and a step larger than the whole bound. Compare exact ranges.
        m = Model(); zero = m.const(1, 0); index = m.const(2, 0)
        array = m.state(1, 2, zero); m.meta("next", array, array)
        m.bad(m.op("neq", m.read(array, index), zero))
        scheduled = tmp / "batch_schedule.btor2"
        scheduled.write_text("\n".join(m.native.lines) + "\n")
        for step in (1, 10, 26, 2147483647):
            output = run([args.binary, "-a", "wlbmc", "-k", 25, "--step", step,
                          "-v", 1, scheduled], env, args.timeout)
            ranges = [(int(first), int(last)) for first, last in
                      re.findall(r"WL memory BMC bound \d+: depths \[(\d+), (\d+)\]", output)]
            expected_ranges = [(first, min(first + step - 1, 25)) for first in range(0, 26, step)]
            assert ranges == expected_ranges, (step, output)
            assert output.count("WL memory BMC formula:") == len(expected_ranges), output
            assert verdict(output) == "Unknown" and "through bound 25" in output, output
        print("PASS CLI batch schedule and final partial interval", flush=True)

        # Shared CEGAR now accepts flat equality, including COI-dead array syntax.
        unsupported = tmp / "equality.btor2"
        unsupported.write_text("1 sort bitvec 1\n2 sort array 1 1\n3 input 2\n"
                               "4 input 2\n5 eq 1 3 4\n6 zero 1\n7 bad 6\n")
        output = run([args.binary, "-a", "wlbmc", "-v", 1, "-k", 0, unsupported], env, args.timeout)
        assert verdict(output) == "Unknown" and "through bound 0" in output
        legacy = subprocess.run([str(args.binary), "-a", "ic3", str(unsupported)],
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
        assert legacy.returncode == 0 and verdict(legacy.stdout) == "Safe", legacy.stdout

        for invalid_step in ("0", "-1"):
            rejected = subprocess.run([str(args.binary), "-a", "wlbmc", "-k", "0",
                                       "--step", invalid_step, str(unsupported)],
                                      text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
            assert rejected.returncode != 0 and "--step" in rejected.stdout, rejected.stdout

        # Same structural sort declared twice; root identity is not a sort ID.
        duplicate_sort = tmp / "duplicate_sort.btor2"
        duplicate_sort.write_text(
            "1 sort bitvec 2\n2 sort array 1 1\n3 sort array 1 1\n"
            "4 sort bitvec 1\n5 zero 1\n6 state 2\n7 init 2 6 5\n"
            "8 state 3\n9 init 3 8 6\n10 next 2 6 8\n11 next 3 8 6\n"
            "12 read 1 8 5\n13 neq 4 12 5\n14 bad 13\n")
        output = run([args.binary, "-a", "wlbmc", "-v", 1, "-k", 3, duplicate_sort], env, args.timeout)
        assert verdict(output) == "Unknown" and "through bound 3" in output
        duplicate_sort.write_text(
            "1 sort bitvec 2\n2 sort array 1 1\n3 sort array 1 1\n"
            "4 sort bitvec 1\n5 zero 1\n6 state 2\n7 init 2 6 5\n"
            "8 state 3\n9 init 3 8 6\n10 next 2 6 8\n11 next 3 8 6\n"
            "12 neq 4 6 8\n13 bad 12\n")
        output = run([args.binary, "-a", "wlbmc", "-v", 1, "-k", 3, duplicate_sort], env, args.timeout)
        assert verdict(output) == "Unknown" and "through bound 3" in output

        # Explicit rejection of nested arrays is common to both backends.
        nested = tmp / "nested.btor2"
        nested.write_text("1 sort bitvec 1\n2 sort array 1 1\n3 sort array 1 2\n"
                          "4 input 3\n5 zero 1\n6 bad 5\n")
        rejection = subprocess.run([str(args.binary), "-a", "wlbmc", "-k", "0", str(nested)],
                                   text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
        assert rejection.returncode != 0 and "non-flat" in rejection.stdout

        # Exercise the *consumer* of PrefixSafe: a delayed read refinement in
        # shared CEGAR requires an exact depth-zero proof before returning Safe.
        m = Model(); zero = m.const(1, 0)
        array = m.state(1, 2, zero); address = m.input(2)
        saved = m.state(1, init=zero)
        m.meta("next", array, array); m.meta("next", saved, m.read(array, address))
        m.bad(saved)
        delayed = tmp / "delayed_cegar.btor2"
        delayed.write_text("\n".join(m.native.lines) + "\n")
        for backend in (() if args.memory_only else ("ic3", "fcar", "bcar", "kind")):
            output = run([args.binary, "-a", backend, "-s", "minicore", "-v", 1,
                          "--wl-no-package-resize", delayed], env, args.timeout)
            assert verdict(output) == "Safe", output
            assert "WL memory BMC bound 0:" in output, output
    print(f"PASS: {checked} bounded checks, scalarized comparisons, {witnesses} internal confirmations, "
          f"{external_replays} external witness replays; capability gates")


if __name__ == "__main__":
    main()
