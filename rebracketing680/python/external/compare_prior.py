"""Compare against the deposited Röhrig certificate; both SHA-256 inputs are pinned."""
import json,sys,importlib.util,hashlib,itertools
from pathlib import Path
from functools import lru_cache
here=Path(__file__).resolve().parent
if __name__=='__main__':
    ckpath=Path(sys.argv[1]).resolve()
    src=Path(sys.argv[2]).resolve()
    certpath=Path(sys.argv[3]).resolve()
    expected = {
        ckpath/'check_c9.py': '9591b7f2c53faef015a1043003ce3b48a270bea6d0bec2f42db57d60167349fb',
        src: '9b18e0501eeaf788168bc5f1edd16f8af246a1312264bf16ed7e1dd447f4f692', certpath: 'bbd4224dfca15519cbc2340a195c11295aa904719c643ced277738688abe0d67'}
    for file, digest in expected.items():
        if hashlib.sha256(file.read_bytes()).hexdigest()!=digest:
            raise ArithmeticError(f'Unexpected source: {file}')
    sys.path.insert(0,str(ckpath))
    import check_c9 as ck
    from shannon.gadget import own_auxiliary,sigma,neutral_from,hetgao,gao,Phi
    from shannon import bpz
    spec=importlib.util.spec_from_file_location('c9_prior',src)
    prior=importlib.util.module_from_spec(spec);spec.loader.exec_module(prior)
    cert=json.loads(certpath.read_text())
    led=ck.C.load_certificates(recomputed=True)
    t=ck.C.theorem2(led); base=ck.C.base_profiles(led)[0];pats=ck.tan_patterns(led,t)
    sts=[a for a in cert['gadgets'] if a['op']=='hetgao']
    prior.extend_patterns(ck,t,base,pats,[s['pattern'] for s in sts])
    options=[]
    for st in sts:
        L,book,_=pats[st['pattern']]
        s=own_auxiliary(L)
        side=(book['JH'],book['JV'],s)
        first=(book['J0'],side[0],side[1])
        raw=[first]+list(itertools.product((book['J0'],neutral_from(L)),side,side))
        ds={}
        for n,h,v in raw:ds.setdefault((n.j0,n.o0,n.h0,n.v0,h.j,h.q,v.j,v.q),(n,h,v))
        options.append((L,list(ds.values())))
    library = dict(base=base.as_tuple(), nodes=[
        dict(name=st['name'],pattern=st['pattern'],left=L.as_tuple(),books=[
            (n.j0,n.o0,n.h0,n.v0,h.j,h.q,v.j,v.q) for n,h,v in opts])
        for st,(L,opts) in zip(sts,options)])
    (here/'prior-library.json').write_text(json.dumps(library,indent=2)+'\n')
    @lru_cache(None)
    def g(i,j,right):
        left,items=options[i]
        n,h,v=items[j]
        return hetgao(left,right,J0=n,JH=h,JV=v)
    static=sigma(gao(sigma(base),base))
    def profile(s):
        g0=g(0,s[0],base);g1=g(1,s[1],base);g2=g(2,s[2],g1);g5=g(3,s[3],static)
        b=bpz.apply_rule(bpz.S3b,[Phi(g0),Phi(g2),Phi(sigma(g5))])
        return b
    def score(s):
        return bpz.apply_code(bpz.K4a,[profile(s)]*4)
    m0=score((0,0,0,0))
    assert m0==int(cert['M'])
    vals=[(score(s),s) for s in itertools.product(*(range(len(v)) for _,v in options))]
    best=max(m for m,s in vals); states=[s for m,s in vals if m==best]
    result=dict(baseline=str(m0),max=str(best),shared_choices=len(vals),max_states=states,
                strictly_above=sum(m>m0 for m,s in vals),floor=ck.C.nth_root_digits(best,680,18))
    print(json.dumps(result))
    (here/'prior-comparison.json').write_text(json.dumps(result,indent=2)+'\n')

    sys.path.insert(0,str(Path(sys.argv[4]).resolve()))
    import global_proof as gp
    allstates=[s for _,s in vals]
    full=[profile(s) for s in allstates]
    if len(set(full))!=len(full) or not all(b[4]==0 and b[5]==b[6] for b in full):
        raise ArithmeticError('Reduction check failed')
    vs=[tuple(b[k] for k in gp.COORDS) for b in full]
    points=gp.corners(vs); terms=gp.effective_terms()
    ref=vs[0]
    left=[]
    for pos in range(4):
        bounds=gp.partition(gp.weight_enclosure(pos,points,terms))
        ids=[i for i,b in enumerate(vs) if gp.could_match(tuple(x-y for x,y in zip(b,ref)),bounds)]
        left.append(ids)
    from math import prod
    result['remaining_per_slot']=[len(ids) for ids in left]
    count=prod(map(len,left))
    result['direct_comparisons']=count
    if count<=100000:
        finals=[(bpz.apply_code(bpz.K4a,[full[i] for i in assignment]),assignment)
                for assignment in itertools.product(*left)]
        maximum=max(m for m,_ in finals)
        result['independent_positions_M']=str(maximum)
        result['maximizers']=[a for m,a in finals if m==maximum]
    print('Independent terminal positions:',result['remaining_per_slot'], count, result.get('maximizers'))
    (here/'prior-comparison.json').write_text(json.dumps(result,indent=2)+'\n')
