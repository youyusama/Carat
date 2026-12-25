# Array equality after repairing one difference

The [BTOR2 smoke test](../run_btor2_smoke.sh) expects **Safe** for
[`array_equality_repair_safe.btor2`](array_equality_repair_safe.btor2).

## Concrete behavior

`A` and `B` have 32-bit indices and 32-bit elements. Each contains `2^32`
elements. Both are initialized uniformly to zero. `A` never changes.

The input `p` is unconstrained and may change every cycle. The register `r`
captures its initial value, so both writes use the same address.

| State | phase | Array B | Saved address r | A == B | Property checked? |
| --- | --- | --- | --- | --- | --- |
| Initial | 0 | All zero | 0 | true | No |
| After first transition | 1 | Only B[p(0)] is 1 | p(0) | false | No |
| After second transition | 2 | All zero | p(0) | true | Yes |
| Later | 2 | All zero | p(0) | true | Yes |

All updates are synchronous. The first transition both writes `B[p]` and
captures `p` into `r`. The second transition uses the already saved `r`.

The bad condition is `phase == 2 && A != B`. There are no input constraints,
no whole-array inputs, and exactly one bad property. The model performs only
two element writes and needs no dense storage.

The following identities hold for any initial address p0.

```
A(0) = B(0) = zero_array
B(1) = write(zero_array, p0, 1)
B(2) = write(B(1), p0, 0) = zero_array
```

All later states hold these values, proving the property for all cycles.

## What this tests in an abstraction

The concrete model compares the two arrays directly. The abstraction
introduces selectors and the residual relation X.

With a fixed selector s matching p0, the three phases give these values.

```
A[s]: 0 -> 0 -> 0
B[s]: 0 -> 1 -> 0
X_AB: true -> true -> true
E_AB = X_AB && (A[s] == B[s]): true -> false -> true
```

Here X_AB means that A and B agree at every address other than s. Both writes
hit s, so they preserve X_AB. If several slots are present, X_AB quantifies
outside their shared address set and E_AB also compares every slot.

With only the current E=false and the local repair information, an abstraction
cannot distinguish a single difference at the repair address from that same
difference plus an additional unobserved difference. A conservative local rule
can therefore retain E=false after repair. X plus a matching slot preserves
the information needed to rule that out.

A fixed-selector abstraction must still justify how it covers p0. The
example assumes a match to illustrate what the residual relation preserves.
