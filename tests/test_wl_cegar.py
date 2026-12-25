#!/usr/bin/env python3
"""Optional end-to-end CEGAR checks across algorithms and preprocessing modes."""
import argparse,os,tempfile
from pathlib import Path
from test_wl_memory_bmc import Model,directed_cases,equality_cases,random_case,random_equality_case,run,verdict

def directed():
    cases=[]
    for w in (2,32,80):
        m=Model(flatten=w<=3);z=m.const(1,0);o=m.const(1,1)
        a=m.state(1,w,z);b=m.state(1,w,z);i=m.input(w)
        m.meta('next',a,m.write(a,i,o));m.meta('next',b,b)
        m.bad(m.op('and',m.ready(),m.op('eq',a,b)))
        cases.append((f'false_equality_BV{w}',m,'Safe',True))
        m=Model(flatten=w<=3);u=m.input(1,w);a=m.state(1,w);b=m.state(1,w)
        m.meta('next',a,u);m.meta('next',b,u)
        m.bad(m.op('and',m.ready(),m.op('neq',a,b)))
        cases.append((f'false_inequality_BV{w}',m,'Safe',True))
        m=Model(flatten=w<=3);u=m.input(1,w);v=m.input(1,w)
        m.bad(m.op('neq',u,v));cases.append((f'free_unsafe_BV{w}',m,'Unsafe',False))
    for name,m,bound,expected in directed_cases()+equality_cases():
        if name in ('replay_restores_coi_choices','eq_hidden_root_completion','eq_in_control','eq_in_address_and_data','eq_array_expression_init'):
            cases.append((name,m,'Unsafe' if expected=='Unsafe' else None,False))
    # COI removes every array but SourceHasArrays must still force full Verify.
    m=Model();u=m.input(2,2);v=m.state(2,2);m.bad(m.ready())
    cases.append(('all_arrays_dead',m,'Unsafe',False))
    # A saved read creates a delayed slot; Safe must close its guard prefix.
    m=Model();z=m.const(1,0);a=m.state(1,2,z);i=m.input(2);saved=m.state(1,init=z)
    m.meta('next',a,a);m.meta('next',saved,m.read(a,i));m.bad(saved)
    cases.append(('prefix_proof',m,'Safe',True))
    # Two saved reads force delay 2 through production refinement from empty precision.
    m=Model();z=m.const(1,0);a=m.state(1,2,z);i=m.input(2)
    first=m.state(1,init=z);second=m.state(1,init=z)
    m.meta('next',a,a);m.meta('next',first,m.read(a,i));m.meta('next',second,first);m.bad(second)
    cases.append(('prefix_proof_delay2',m,'Safe',True))
    m=Model(flatten=False);z=m.const(1,0);o=m.const(1,1);a=m.state(1,32,z);b=m.state(1,32,o);i=m.input(32)
    m.meta('next',a,a);m.meta('next',b,b);m.bad(m.op('eq',m.write(a,i,o),b))
    cases.append(('background_difference',m,'Safe',True))
    # Both same-sort arrays remain in COI, with independent zero/hold semantics.
    # Refining one must not mark the other's equal-valued address as represented.
    for separate_addresses in (False, True):
        m=Model();z=m.const(1,0);a=m.state(1,2,z);b=m.state(1,2,z)
        i=m.input(2);j=m.input(2) if separate_addresses else i
        m.meta('next',a,a);m.meta('next',b,b)
        m.bad(m.op('or',m.read(a,i),m.read(b,j)))
        cases.append((f'independent_slots_addresses_{int(separate_addresses)}',m,'Safe',True))
    return cases

p=argparse.ArgumentParser();p.add_argument('--binary',default='build/carat');p.add_argument('--random',type=int,default=20);p.add_argument('--quick',action='store_true');p.add_argument('--validate-aig-trace',action='store_true');a=p.parse_args()
binary=[a.binary]+(['--wl-validate-aig-trace'] if a.validate_aig_trace else [])
root=Path(__file__).resolve().parents[1];env=os.environ.copy();env['LD_LIBRARY_PATH']=str(root/'deps/btor2tools/build/lib')+':'+env.get('LD_LIBRARY_PATH','')
checks=confirmed=refined=unknown=0
with tempfile.TemporaryDirectory(prefix='wl-cegar-') as tmp:
    tmp=Path(tmp);native=tmp/'native.btor2';flat=tmp/'flat.btor2'
    configs=[(alg,coi,resize,eq) for alg in ('ic3','fcar','bcar','kind','bmc') for coi,resize,eq in ((0,0,0),(0,1,2),(1,1,2))]
    if a.quick:configs=[('ic3',0,1,2),('bcar',1,0,0),('kind',0,1,2)]
    for name,m,expected,needs_refinement in directed():
        native.write_text('\n'.join(m.native.lines)+'\n')
        for alg,coi,resize,eq in configs:
            args=binary+['-a',alg,'-s','minicore','-v',1,'--eq',eq,'-k',4]
            # Only delay coverage requires the separate short-prefix BMC check.
            if name.startswith('prefix_proof'):args+=['--wl-coverage','dc']
            if coi:args+=['--wl-no-coi']
            if not resize:args+=['--wl-no-package-resize']
            output=run(args+[native],env,40);v=verdict(output);checks+=1
            if expected is not None:
                allowed={'Unknown'} if alg=='bmc' and expected=='Safe' else ({'Safe','Unknown'} if alg=='kind' and expected=='Safe' else {expected})
                assert v in allowed,(name,alg,coi,resize,eq,allowed,output)
                assert 'Boolean completion Unknown' not in output and 'verification Unknown' not in output,(name,output)
            if v=='Unsafe':assert 'confirmed' in output,(name,output);confirmed+=1
            if needs_refinement:assert 'array refinement' in output,(name,output)
            if name=='prefix_proof' and v=='Safe':assert 'guard prefix check' in output and 'WL memory BMC bound 0:' in output,(name,output)
            if name=='prefix_proof_delay2' and v=='Safe':
                assert 'max_delay=2' in output and 'guard prefix check through 1' in output,(name,output)
                assert 'WL memory BMC bound 1: depths [0, 1]' in output,(name,output)
                assert output.count('WL memory BMC formula:') == 1,(name,output)
            if 'array refinement' in output:refined+=1
            if v=='Unknown':unknown+=1
        print('PASS directed',name,flush=True)
    for name,m,bound,expected in [random_case(i) for i in range(a.random)]+[random_equality_case(i) for i in range(a.random)]:
        native.write_text('\n'.join(m.native.lines)+'\n');flat.write_text('\n'.join(m.flat.lines)+'\n')
        ref=run([a.binary,'-a','bmc','-s','minicore','--wl-no-package-resize','-k',bound,flat],env,30)
        ref_sat=verdict(ref)=='Unsafe'
        for alg in ('bmc','ic3','kind'):
            output=run(binary+['-a',alg,'-s','minicore','-v',1,'-k',bound,native],env,40)
            v=verdict(output);checks+=1
            if v=='Unsafe':
                assert 'confirmed' in output,(name,output)
                if alg=='bmc':assert ref_sat,(name,output,ref)
                confirmed+=1
            if v=='Safe':assert not ref_sat,(name,output,ref)
            if v=='Unknown':unknown+=1
            if 'array refinement' in output:refined+=1
        print('PASS random',name,flush=True)
    name,m,_,_=next(c for c in directed() if c[0]=='free_unsafe_BV32');native.write_text('\n'.join(m.native.lines)+'\n')
    witness_dir=tmp/'witness';witness_dir.mkdir()
    output=run(binary+['-a','ic3','-s','minicore','-v',1,'-w',witness_dir,native],env,30)
    assert verdict(output)=='Unsafe' and 'witness export for BTOR2 models with arrays is unsupported' in output,output
    assert not list(witness_dir.iterdir());checks+=1;confirmed+=1
    m=Model(flatten=False);u=m.input(1,32);i=m.input(32);v=m.input(1);w=u
    for n in range(544):w=m.write(w,i,v)
    m.bad(m.op('eq',u,w));native.write_text('\n'.join(m.native.lines)+'\n')
    for alg in ('ic3',):
        output=run(binary+['-a',alg,'-v',1,'-k',1,native],env,30)
        # With no selected points, abstraction no longer traverses the
        # write chain. The concrete array can satisfy this equality.
        assert verdict(output)=='Unsafe' and 'SourceIR Verify' in output,output
        confirmed+=1
        checks+=1
    # Exercise deep unrolling with equality without also making the independent
    # equality closure quadratic in a long array-expression chain.
    m=Model(flatten=False);u=m.input(1,32);i=m.input(32);v=m.input(1)
    q=m.op('eq',u,m.write(u,i,v))
    for n in range(544):q=m.op('not',q)
    m.bad(q);native.write_text('\n'.join(m.native.lines)+'\n')
    output=run(binary+['-a','wlbmc','-v',1,'-k',1,native],env,30)
    assert verdict(output)=='Unsafe' and 'concrete replay confirmed' in output,output
    checks+=1;confirmed+=1
    # Preprocessing can collapse the repeated writes and the matching read.
    m=Model(flatten=False);u=m.input(1,32);i=m.const(32,0);v=m.const(1,1);w=u
    for n in range(544):w=m.write(w,i,v)
    m.bad(m.op('eq',m.read(w,i),m.const(1,0)))
    native.write_text('\n'.join(m.native.lines)+'\n')
    for resize in (False,True):
        args=binary+['-a','ic3','-s','minicore','-v',1]
        if not resize:args+=['--wl-no-package-resize']
        output=run(args+[native],env,30)
        assert verdict(output)=='Safe',output
        checks+=1
        if 'array refinement' in output:refined+=1
    print('PASS directed deep_selected_read',flush=True)
print(f'PASS {checks} production CEGAR checks; {confirmed} verified Unsafe; {refined} runs refined; {unknown} Unknown (including bounded proofs)')
