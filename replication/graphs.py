"""Finite checks for paper C. Python 3.10+, no dependencies."""
from itertools import product, combinations
from random import Random
import pathlib,csv,math
OUT=pathlib.Path(__file__).resolve().parent/'data'
def write(name,rows):
    with open(OUT/name,'w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def reach(g,F=()):
    seen={0};todo=[0]
    while todo:
        u=todo.pop()
        for v in g[u]:
            if (u,v) not in F and v not in seen:
                todo.append(v);seen.add(v)
    return seen
def graph(n,E):
    g=[set() for _ in range(n)]
    for u,v in E:g[u].add(v)
    return g
def oracle(n,E):
    g=graph(n,E);R=reach(g)
    pred={v:{u for u in R if v in g[u]} for v in R}
    # Iterative dominator sets, independent of edge deletion oracle.
    dom={v:({0} if v==0 else R.copy()) for v in R}
    while True:
        old={u:v.copy() for u,v in dom.items()}
        for v in R-{0}:dom[v]={v}|set.intersection(*(old[p] for p in pred[v]))
        if dom==old:break
    tree={v:[] for v in R};bridge={}
    for v in R-{0}:
        tree[max(dom[v]-{v},key=lambda u:len(dom[u]))].append(v)
        outside=[u for u in pred[v] if v not in dom[u]]
        if len(outside)==1:bridge[v]=outside[0]
    tin={};tout={}
    def dfs(u):
        tin[u]=len(tin)
        for v in tree[u]:dfs(v)
        tout[u]=len(tin)
    dfs(0)
    def query(x,u,v):
        return x in R and (bridge.get(v)!=u or not tin[v]<=tin[x]<tout[v])
    return query
def alltests():
    rng=Random(331);rows=[]
    for n,d,cases in [(4,2,3**9),(12,4,100),(32,6,25)]:
        universe=[(u,v) for u in range(n) for v in range(1,n) if v!=u]
        weights=product(range(3),repeat=9) if n==4 else ([rng.randint(1,d) if rng.random()<0.18 else 0 for _ in universe] for _ in range(cases))
        checks=0
        for ws in weights:
            for j in range(1,d+1):
                edges=[e for e,w in zip(universe,ws) if w>=j]
                g=graph(n,edges);Q=oracle(n,edges)
                for e in [(-1,-1)]+(universe if n==4 else rng.sample(universe,30)):
                    R=reach(g,{e})
                    for x in range(n):
                        assert Q(x,*e)==(x in R)
                        checks+=1
        print('oracle',n,d,cases,checks)
        rows.append(dict(n=n,d=d,graphs=cases,checks=checks))
    write('oracle.csv',rows)
def position():
    rows=[]
    for k,p,d,t in [(1,6,2,3),(2,5,2,2),(3,4,2,1),(2,5,3,1)]:
        b=2**(k-1);skeleton=set((a-1,2*a+j-1) for a in range(1,b) for j in (0,1))
        base=2*b-1
        start=base+p*b
        paths=[[b-1+i]+list(range(base+i*p,base+(i+1)*p)) for i in range(b)]
        for path in paths:skeleton.update(zip(path,path[1:]))
        queries=[]
        for i,path in enumerate(paths):
            F=set();a=b+i
            while a>1:F.add((a//2-1,(a^1)-1));a//=2
            for h in range(p):queries.append((i,h,F|{(path[h],path[h+1])}))
        signatures=set();checks=0
        for X in product(combinations(range(1,p+1),d),repeat=b*t):
            bits=0
            for j in range(d):
                edges=skeleton|{(path[z],start+v) for i,path in enumerate(paths) for v in range(t) for z in X[i*t+v][j:]}
                g=graph(start+t,edges)
                for i,h,F in queries:
                    assert len(F)==k and F<=skeleton
                    R=reach(g,F)
                    for v in range(t):
                        bit=start+v in R
                        assert bit==(X[i*t+v][j]<=h)
                        bits=2*bits+bit;checks+=1
            signatures.add(bits)
        assert len(signatures)==math.comb(p,d)**(b*t)
        print('position',k,p,d,t,len(signatures),checks)
        rows.append(dict(k=k,p=p,d=d,t=t,graphs=len(signatures),checks=checks))
    write('positions.csv',rows)
def update():
    rows=[]
    for b in [8,16,32,64,128]:
        n=3*b+1
        E={(i,i+1) for i in range(b)}|{(b,u) for u in range(b+1,2*b+1)}|{(u,v) for u in range(b+1,2*b+1) for v in range(2*b+1,3*b+1)}
        forced=set()
        for i in range(b):
            h=b+1+i;E.add((b-i-1,h))
            g=graph(n,E);F={(b-i-1,b-i)}
            R=reach(g,F)
            assert R&set(range(b+1,2*b+1))=={h}
            for t in range(2*b+1,3*b+1):
                assert t in R and (h,t) in E
                forced.add((h,t))
        assert len(forced)==b*b
        print('sequence',n,b,len(forced),max(0,b*b-4*n))
        rows.append(dict(n=n,b=b,forced=len(forced),guaranteed_additions=max(0,b*b-4*n)))
    write('updates.csv',rows)
if __name__=='__main__':
    alltests();position();update()
