// Include the pass implementation only to export proof obligations in this
// local test. The production API exposes no reconstruction internals.
#include "Btor2Frontend.h"
#include "model/ArraySimplifier.cpp"
#include <fstream>
#include <iostream>
#include <random>

using namespace car;
static size_t checks = 0;
static void Check(bool ok, const std::string &why) {
    ++checks;
    if (!ok) throw std::runtime_error(why);
}
struct Model {
    Btor2IR ir;
    int64_t bit, array, zero, one;
    Model() {
        bit = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_bitvec, 1, 0, 0});
        array = ir.AddSort({ir.FreshId(), BTOR2_TAG_SORT_array, 0, bit, bit});
        zero = Add(BTOR2_TAG_zero, bit); one = Add(BTOR2_TAG_one, bit);
    }
    int64_t Add(Btor2Tag t, int64_t sort, std::initializer_list<int64_t> args={}) {
        Btor2IRNode n; n.id=ir.FreshId(); n.tag=t; n.sortId=sort; n.nargs=args.size();
        std::copy(args.begin(),args.end(),n.args.begin()); ir.AddNode(n); return n.id;
    }
    int64_t Eq(int64_t a,int64_t b) { return Add(BTOR2_TAG_eq,bit,{a,b}); }
    int64_t And(int64_t a,int64_t b) { return Add(BTOR2_TAG_and,bit,{a,b}); }
    int64_t Or(int64_t a,int64_t b) { return Add(BTOR2_TAG_or,bit,{a,b}); }
    int64_t Write(int64_t a,int64_t i,int64_t v) { return Add(BTOR2_TAG_write,array,{a,i,v}); }
    int64_t Read(int64_t a,int64_t i) { return Add(BTOR2_TAG_read,bit,{a,i}); }
    int64_t Input() { return Add(BTOR2_TAG_input,array); }
    void Constraint(int64_t e) { Add(BTOR2_TAG_constraint,0,{e}); }
    void Bad(int64_t e) { Add(BTOR2_TAG_bad,0,{e}); }
};
static ArrayValue Array(unsigned bits) {
    ArrayValue a; a.defaultValue=BitVector::Zero(1);
    for (unsigned i=0;i<2;++i)
        a.entries.push_back({BitVector::FromUInt64(1,i), BitVector::FromUInt64(1,(bits>>i)&1)});
    return a;
}
static bool Legal(const WLSimulator::Execution &e) {
    return e.bad.back() && std::all_of(e.constraintsHold.begin(),e.constraintsHold.end(),[](bool x){return x;});
}
// Independent exhaustive reachability on two-cell, one-bit arrays. Neither
// SAT encoding nor the simplifier's expression evaluator supplies the oracle.
static std::set<std::string> Enumerate(const Btor2IR &ir, const ArraySimplifier *pass=nullptr,
                                     const Btor2IR *original=nullptr, unsigned frames=1) {
    struct Port { int64_t id; bool array, state; unsigned time; };
    std::vector<Port> ports;
    std::set<int64_t> initialized, updated;
    for (const auto &n:ir.Nodes()) {
        if(n.tag==BTOR2_TAG_init) initialized.insert(n.args[0]);
        if(n.tag==BTOR2_TAG_next) updated.insert(n.args[0]);
    }
    unsigned bits=0;
    for(unsigned t=0;t<frames;++t) for(const auto &n:ir.Nodes()) {
        bool state=n.tag==BTOR2_TAG_state;
        if (!state && n.tag!=BTOR2_TAG_input) continue;
        if(state && (t==0?initialized:updated).count(n.id)) continue;
        bool array=ir.Sort(n.sortId).tag==BTOR2_TAG_SORT_array;
        bits+=array?2:1; ports.push_back({n.id,array,state,t});
    }
    Check(bits<23,"exhaustive fixture too large");
    std::set<std::string> outcomes;
    for(uint64_t mask=0;mask<(uint64_t(1)<<bits);++mask) {
        WLTrace trace; trace.steps.resize(frames); unsigned shift=0;
        for(const auto &p:ports) {
            auto &s=trace.steps[p.time];
            if(p.array) (p.state?s.arrayStateValues:s.arrayInputValues)[p.id]=Array((mask>>shift)&3);
            else (p.state?s.stateValues:s.inputValues)[p.id]=BitVector::FromUInt64(1,(mask>>shift)&1);
            shift+=p.array?2:1;
        }
        auto e=WLSimulator(ir).Simulate(trace,{});
        if(!Legal(e)) continue;
        if(pass) {
            pass->RestoreTrace(trace,ir);
            WLSimulator::CompleteCoiChoices(*original,ir,trace);
            auto result=WLSimulator(*original).Verify(trace);
            Check(result.kind==WLSimulator::VerificationKind::Confirmed,"restored source trace: "+result.reason);
        }
        outcomes.insert("reachable");
    }
    return outcomes;
}
static void Compare(Model &m, int removed, unsigned frames=1) {
    ArraySimplifier pass(m.ir);
    Check(int(pass.Stats().comparisonsBefore-pass.Stats().comparisonsAfter)==removed,"comparison count");
    Check(Enumerate(m.ir,nullptr,nullptr,frames)==Enumerate(pass.IR(),&pass,&m.ir,frames),"bad reachability changed");
}
static void Constraints() {
    for(bool neg:{false,true}) {
        Model m; auto a=m.Input(),b=m.Input(),c=m.Input();
        m.Constraint(m.And(m.Eq(b,m.Write(a,m.zero,m.one)),m.Eq(c,b)));
        auto r=m.Read(c,m.zero); m.Bad(neg?-r:r); Compare(m,2);
    }
    { Model m; auto a=m.Input(), b=m.Input(); m.Constraint(m.Eq(a,b)); m.Bad(m.Eq(a,b)); Compare(m,2); }
    { Model m; auto a=m.Input(), b=m.Input();
      m.Constraint(-m.Add(BTOR2_TAG_neq,m.bit,{a,b}));m.Bad(m.Eq(a,b));Compare(m,2); }
    { Model m; auto a=m.Input(), b=m.Input(); auto p=m.Add(BTOR2_TAG_input,m.bit);
      m.Constraint(m.Or(m.And(p,m.Eq(b,a)),m.And(-p,m.Eq(b,m.Write(a,m.zero,m.one)))));
      m.Bad(m.Read(b,m.zero)); Compare(m,2); }
    // Dependencies introduced by OR merging need closing in reconstruction,
    // including a variable that remains free in the other branch.
    { Model m; auto a=m.Input(),b=m.Input();auto p=m.Add(BTOR2_TAG_input,m.bit);
      m.Constraint(m.Or(m.And(p,m.Eq(b,a)),m.And(-p,m.Eq(a,m.Write(b,m.zero,m.one)))));
      m.Bad(m.Read(a,m.zero));Compare(m,0); }
    { Model m; auto a=m.Input(),b=m.Input(),c=m.Input();auto p=m.Add(BTOR2_TAG_input,m.bit);
      m.Constraint(m.Or(m.And(p,m.Eq(c,b)),m.And(-p,m.Eq(b,a))));
      m.Bad(m.Read(c,m.zero));Compare(m,2); }
    // Contradictory definitions and nonexclusive branches must not be dropped.
    { Model m; auto a=m.Input(), b=m.Input();
      m.Constraint(m.And(m.Eq(b,m.Write(a,m.zero,m.zero)),m.Eq(b,m.Write(a,m.zero,m.one))));
      m.Bad(m.one); Compare(m,0); }
    { Model m; auto a=m.Input(), b=m.Input(); auto p=m.Add(BTOR2_TAG_input,m.bit),q=m.Add(BTOR2_TAG_input,m.bit);
      m.Constraint(m.Or(m.And(p,m.Eq(b,a)),m.And(q,m.Eq(b,m.Write(a,m.zero,m.one)))));
      m.Bad(m.Read(b,m.zero)); Compare(m,0); }
    // A definition hidden under negation is not an asserted definition.
    { Model m; auto a=m.Input(),b=m.Input();m.Constraint(-m.Eq(a,b));m.Bad(m.Read(a,m.zero));Compare(m,0); }
    // Mutually dependent definitions / alias init loops are conservatively kept.
    { Model m; auto a=m.Input(),b=m.Input();
      m.Constraint(m.And(m.Eq(a,m.Write(b,m.zero,m.one)),m.Eq(b,m.Write(a,m.one,m.zero))));
      m.Bad(m.Read(a,m.zero));Compare(m,0); }
    { Model m; auto a=m.Input(),s=m.Add(BTOR2_TAG_state,m.array);
      m.Add(BTOR2_TAG_init,m.array,{s,a});m.Constraint(m.Eq(a,s));m.Bad(m.one);
      ArraySimplifier p(m.ir);Check(p.Stats().definedInputs==0,"init loop retained"); }
}
static void Algebra() {
    for(bool neq:{false,true}) {
        Model m; auto a=m.Input(),i=m.Add(BTOR2_TAG_input,m.bit),v=m.Add(BTOR2_TAG_input,m.bit);
        auto w=m.Write(a,i,v); auto r=m.Eq(w,a);m.Bad(neq?-r:r);Compare(m,1);
    }
    {Model m; auto a=m.Input();auto w=m.Write(m.Write(a,m.zero,m.one),m.zero,m.zero);
     m.Bad(m.Eq(w,m.Write(a,m.zero,m.zero)));Compare(m,1);}
    {Model m;auto a=m.Input();m.Bad(m.Eq(m.Write(a,m.zero,m.Read(a,m.zero)),a));Compare(m,1);}
}
static void FixedAddresses() {
    // A read may bypass a disjoint store, but next must still see the store.
    {
        Model m;
        auto a = m.Add(BTOR2_TAG_state, m.array);
        auto w = m.Write(a, m.zero, m.one);
        auto next = m.Add(BTOR2_TAG_next, m.array, {a, w});
        auto bad = m.Add(BTOR2_TAG_bad, 0, {m.Read(w, m.one)});
        ArraySimplifier pass(m.ir);
        const auto &ir = pass.IR();
        Check(ir.Node(ir.Node(next).args[1]).tag == BTOR2_TAG_write, "lost shared write");
        const auto &read = ir.Node(ir.Node(bad).args[0]);
        Check(read.tag == BTOR2_TAG_read && read.args[0] == a, "disjoint read retained the write");
        Compare(m, 0, 2);
    }
    for (bool same : {false, true}) {
        Model m;
        auto i = m.Add(BTOR2_TAG_input, m.bit), j = m.Add(BTOR2_TAG_input, m.bit);
        auto c = m.Add(BTOR2_TAG_input, m.bit);
        auto left = m.Write(m.Input(), i, m.zero), right = m.Write(m.Input(), same ? i : j, m.one);
        auto arr = m.Add(BTOR2_TAG_ite, m.array, {c, left, right});
        auto bad = m.Add(BTOR2_TAG_bad, 0, {m.Read(arr, i)});
        ArraySimplifier pass(m.ir);
        auto result = pass.IR().Node(bad).args[0];
        Check(same ? result == -c : pass.IR().Node(result).tag == BTOR2_TAG_read,
              "conditional store ignored a possible alias");
        Compare(m, 0);
    }
    {
        Model m;
        auto wide = m.ir.AddSort({m.ir.FreshId(), BTOR2_TAG_SORT_bitvec, 80});
        auto pair = m.ir.AddSort({m.ir.FreshId(), BTOR2_TAG_SORT_bitvec, 160});
        auto array = m.ir.AddSort({m.ir.FreshId(), BTOR2_TAG_SORT_array, 0, wide, m.bit});
        auto a = m.Add(BTOR2_TAG_input, array), x = m.Add(BTOR2_TAG_state, wide);
        auto zero = m.Add(BTOR2_TAG_zero, wide), one = m.Add(BTOR2_TAG_one, wide);
        m.Add(BTOR2_TAG_init, wide, {x, zero});
        m.Add(BTOR2_TAG_next, wide, {x, one});
        auto wrap = m.Add(BTOR2_TAG_add, wide, {-zero, one});
        auto concat = m.Add(BTOR2_TAG_concat, pair, {one, x});
        auto low = m.Add(BTOR2_TAG_slice, wide, {concat});
        m.ir.MutableNode(low).args[1] = 79;
        auto index = m.Add(BTOR2_TAG_add, wide, {low, wrap});
        auto w = m.Add(BTOR2_TAG_write, array, {a, index, m.one});
        auto r = m.Read(w, x);
        auto amount = m.Add(BTOR2_TAG_constd, wide);
        m.ir.MutableNode(amount).constant = "4294967296";
        auto shift = m.Add(BTOR2_TAG_sll, wide, {one, amount});
        auto bad = m.Add(BTOR2_TAG_bad, 0, {m.And(r, m.Eq(shift, zero))});
        ArraySimplifier pass(m.ir);
        Check(pass.IR().Constant(pass.IR().Node(bad).args[0]).value().IsOne(),
              "wide constant folding and slice cancellation did not expose a same-address read");
    }
}
static void Valid() {
    for(int variant=0;variant<5;++variant) {
        Model m;auto a=m.Input(),s=m.Add(BTOR2_TAG_state,m.array);
        auto reset=m.Add(BTOR2_TAG_state,m.bit),valid=m.Add(BTOR2_TAG_state,m.bit);
        auto t=m.Eq(a,m.Write(s,m.zero,m.one));
        auto nv=m.Add(BTOR2_TAG_ite,m.bit,{reset,m.And(valid,t),m.one});
        m.Add(BTOR2_TAG_init,m.bit,{reset,m.zero});m.Add(BTOR2_TAG_next,m.bit,{reset,m.one});
        m.Add(BTOR2_TAG_init,m.bit,{valid,m.zero});m.Add(BTOR2_TAG_next,m.bit,{valid,nv});
        m.Add(BTOR2_TAG_init,m.array,{s,m.zero});m.Add(BTOR2_TAG_next,m.array,{s,a});
        if(variant==2) m.Constraint(m.Read(a,m.one)); // terminal-frame dependency
        if(variant==3) m.ir.MutableNode(nv).args[1]=m.Or(valid,t); // not absorbing
        auto bad=m.Read(variant==1?a:s,m.zero);
        m.Bad(variant==4?bad:m.And(valid,bad));
        ArraySimplifier p(m.ir);
        Check(p.Stats().definedInputs==(variant==0?1:0),"valid applicability boundary");
        for(unsigned frames:{1,2,3})
            Check(Enumerate(m.ir,nullptr,nullptr,frames)==Enumerate(p.IR(),&p,&m.ir,frames),"valid temporal boundary");
    }
    { Model m;auto a=m.Input(),b=m.Input();
      auto reset=m.Add(BTOR2_TAG_state,m.bit),valid=m.Add(BTOR2_TAG_state,m.bit);
      auto p=m.Add(BTOR2_TAG_input,m.bit);
      auto t=m.Or(m.And(p,m.Eq(a,m.Write(b,m.zero,m.one))),
                  m.And(-p,m.Eq(b,m.Write(a,m.one,m.zero))));
      auto nv=m.Add(BTOR2_TAG_ite,m.bit,{reset,m.And(valid,t),m.one});
      m.Add(BTOR2_TAG_init,m.bit,{reset,m.zero});m.Add(BTOR2_TAG_next,m.bit,{reset,m.one});
      m.Add(BTOR2_TAG_init,m.bit,{valid,m.zero});m.Add(BTOR2_TAG_next,m.bit,{valid,nv});m.Bad(valid);
      ArraySimplifier pass(m.ir);Check(pass.Stats().definedInputs==0,"cross-branch valid cycle retained"); }
}
static void Deep() {
    Model m;auto a=m.Input(), b=m.Input(); auto expr=a;
    for(int i=0;i<10000;++i)expr=m.Write(expr,i%2?m.one:m.zero,i%3?m.one:m.zero);
    m.Constraint(m.Eq(b,expr));m.Bad(m.Read(b,m.zero));
    Btor2IR reversed; reversed.CopySortsFrom(m.ir);
    for(auto i=m.ir.Nodes().rbegin();i!=m.ir.Nodes().rend();++i)reversed.AddNode(*i);
    m.ir=std::move(reversed);
    ArraySimplifier p(m.ir);Check(p.Stats().comparisonsAfter==0,"deep/reversed DAG");
}
static void RandomConstraints() {
    std::mt19937 random(4171);
    for(unsigned trial=0;trial<100;++trial) {
        Model m; auto a=m.Input(),b=m.Input();
        auto p=m.Add(BTOR2_TAG_input,m.bit),q=m.Add(BTOR2_TAG_input,m.bit);
        std::vector<int64_t> terms{p,-p,q,-q,m.one,m.zero,
            m.Eq(a,b), m.Eq(a,m.Write(b,m.zero,m.one)),
            m.Eq(b,m.Write(a,m.one,m.zero)), m.Read(a,m.zero),m.Read(b,m.one)};
        for(unsigned i=0;i<8;++i) {
            auto x=terms[random()%terms.size()],y=terms[random()%terms.size()];
            terms.push_back(random()%2?m.And(x,y):m.Or(x,y));
        }
        m.Constraint(terms.back());m.Bad(random()%2?m.Read(a,p):-m.Read(b,q));
        ArraySimplifier pass(m.ir);
        try {
            Check(Enumerate(m.ir)==Enumerate(pass.IR(),&pass,&m.ir),"random reachability");
        } catch(const std::exception &e) {
            throw std::runtime_error("random constraint "+std::to_string(trial)+": "+e.what());
        }
    }
}
static void Dump(const char *source,const char *path) {
    auto original=Btor2Frontend::LoadIR(source);Builder b(original);b.Run();auto out=b.Output(true);
    std::ofstream f(path);
    for(const auto &[id,s]:b.ir.Sorts()) f<<"S "<<id<<' '<<s.tag<<' '<<s.width<<' '<<s.indexSort<<' '<<s.elementSort<<'\n';
    for(const auto &n:b.ir.Nodes()) {
        f<<"N "<<n.id<<' '<<n.tag<<' '<<n.sortId<<' '<<n.nargs;
        for(auto arg:n.args)f<<' '<<arg;
        f<<' '<<(n.constant.empty()?"_":n.constant)<<'\n';
    }
    for(const auto &n:out.Nodes()) if(Statement(n.tag)) {
        f<<"T "<<n.id;for(auto arg:n.args)f<<' '<<arg;f<<'\n';
    }
    for(const auto &[port,value]:b.definitions) f<<"D "<<port<<' '<<value<<'\n';
    for(auto id:b.privateInputs)f<<"F "<<id<<' '<<b.ir.Node(id).symbol.substr(std::string("wl.array.fallback.").size())<<'\n';
    std::cout<<Comparisons(original)<<" -> "<<Comparisons(b.Output(false))<<" definitions="<<b.definitions.size()<<'\n';
}
int main(int argc,char **argv) {
    try {
        if(argc==4 && std::string(argv[1])=="--dump") {Dump(argv[2],argv[3]);return 0;}
        Constraints(); Algebra(); FixedAddresses(); Valid(); RandomConstraints(); Deep();
        std::cout<<"PASS "<<checks<<" simplification/reconstruction checks\n";
    } catch(const std::exception &e) {std::cerr<<e.what()<<'\n';return 1;}
}
