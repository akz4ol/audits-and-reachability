"""Independent finite checks for the research note. Standard library, Python 3.9+."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations as choose, product, combinations_with_replacement as multisets
from math import comb
from random import Random
from collections import Counter, deque
rng=Random(244)

def allocations(m,h):
    for a in multisets(range(h),m):
        d=Counter(a)
        yield tuple(d[i] for i in range(h))

def B():
    # Compute the hypergeometric ratios using d draws, independently of the derivation.
    total=0
    for r,m in [(1,2),(2,3),(3,4)]:
        for trial in range(5):
            vectors=[tuple(rng.randint(-3,3) for _ in range(r)) for _ in range(m)]+[(0,)*r]*m
            norm=lambda v:sum(a*a for a in v)
            P=m+1+max(map(norm,vectors))
            T=1000*(r+1)*(m+1)**4*P**4
            unaudited=[[T+s*v[j] for v in vectors] for j in range(r) for s in (-1,1)]
            unaudited.append([T+norm(v) for v in vectors])
            def scaled(row,d):
                x=F(2**m)
                for u,k in zip(row,d):
                    x*=F(comb(u,k),comb(2*T,k))
                return x
            baseline=2*r+F(1,T)
            best=F(0)
            for d in allocations(m,2*m):
                val=sum(scaled(row,d) for row in unaudited[:-1])+scaled(unaudited[-1],d)/T
                if max(d)>1: assert val<baseline
                else:
                    target=norm([sum(c*v[j] for c,v in zip(d,vectors)) for j in range(r)])
                    assert abs((val-baseline)*T*T-target)<F(1,4)
                total+=1
                best=max(best,val)
            ref=max(norm([sum(c*v[j] for c,v in zip(sel,vectors)) for j in range(r)])
                    for sel in product(range(2),repeat=m))
            assert round((best-baseline)*T*T)==ref
    print('B: exact arithmetic checked',total,'allocations over 15 integer vector instances.')
    # Full non-symmetrized check of the two-family game via primal and dual strategies.
    plans=[set(p) for n in range(6) for p in choose(range(10),n)
           if n+2*len({i//5 for i in p})<=7]
    defects=[set(d) for d in choose(range(10),2)]
    def w(p):
        return { (0,5):F(3,106),(1,2):F(50,5300)}.get(tuple(sorted(Counter(i//5 for i in p).get(j,0) for j in [0,1])),0)
    def dual(d):return F(48,53*20) if len({i//5 for i in d})==1 else F(5,53*25)
    assert sum(map(w,plans))==sum(map(dual,defects))==1
    assert min(sum(dual(d) for d in defects if not d&p) for p in plans)==F(24,53)
    assert max(sum(w(p) for p in plans if not d&p) for d in defects)==F(24,53)
    assert next(n for n in range(1001) if 20*comb(979,n)<=comb(1000,n))==132
    print('B: primal/dual certificate 24/53 verified against',len(plans),'plans and',len(defects),'omission sets. Uniform sample 132.')

def C():
    # Root=0, prefix lengths 1..p. Number p+1 is first terminal.
    def reach(edges,j,F):
        out={}
        for (a,b),w in edges.items():
            if w>=j and (a,b) not in F:out.setdefault(a,[]).append(b)
        q=deque([0]); seen={0}
        while q:
            for v in out.get(q.popleft(),[]):
                if v not in seen:seen.add(v);q.append(v)
        return seen
    cases=0
    for p,d,t in [(5,2,3),(6,3,2),(7,4,2)]:
        signatures=set()
        for choices in product(choose(range(1,p+1),d),repeat=t):
            e={(i-1,i):d for i in range(1,p+1)}
            for v,seq in enumerate(choices,p+1):
                for j,i in enumerate(seq,1):e[i,v]=j
            bits=[]
            for j in range(1,d+1):
                for h in range(p):
                    R=reach(e,j,{(h,h+1)})
                    for v,seq in enumerate(choices,p+1):
                        bit=v in R
                        assert bit==(seq[j-1]<=h)
                        bits.append(bit)
            signatures.add(tuple(bits));cases+=1
        assert len(signatures)==comb(p,d)**t
    print('C: decoded all',cases,'graphs in three families by one-edge queries.')
    count=0
    for k,d,t in product(range(1,4),range(1,5),(2,5)):
        b=2**(k-1);g={}
        for a in range(1,b):
            for i in (2*a,2*a+1):g[a-1,i-1]=d
        for i in range(b):
            path=[b-1+i]+[2*b-1+i*(d-1)+j for j in range(d-1)]
            for u,v in zip(path,path[1:]):g[u,v]=d
            for j,u in enumerate(path,1):
                for v in range(-t,0):g[u,v]=j
        # Enumerate all failure sets for small instances, verify each terminal edge
        # by isolating its tail using a breadth-first traversal on the internal DAG.
        inner={e:w for e,w in g.items() if e[1]>=0}
        needed=set()
        for s in range(k+1):
            for Fset in choose(inner,s):
                R=reach(inner,1,set(Fset))
                for j in range(1,d+1):
                    candidates=[e for e,w in g.items() if e[1]==-1 and w>=j and e[0] in R]
                    if len(candidates)==1:needed.add(candidates[0][0])
        assert len(needed)==b*d
        count+=len(needed)*t
    print('C: BFS enumerated structural failures for all 24 earlier graphs, confirming',count,'forced edges.')

def geometry():
    # Three colors, two vertices each. Check all 2^12 tripartite graphs.
    # Check planar generators, directly enumerate two instances and verify
    # the numerical tail bound for all graph masks.
    p=[(F(15,17),F(8,17)),(F(3,5),F(4,5))]
    labels=p+[(-x,-y) for x,y in p]
    edges=[(i,j,a,b) for i,j in choose(range(3),2) for a,b in product(range(2),repeat=2)]
    eta=F(1,32)
    for x,y in p:
        assert x*x+y*y==1
    for i,j in choose(range(4),2):
        assert sum(a*b for a,b in zip(labels[i],labels[j]))<=1-2*eta
    # Independent exact enumeration of planar scaffold subset sums.
    g=[tuple(s*(labels[i+1][j]-labels[i][j])/2 for j in range(2))
       for i in range(2) for s in (-1,1)]
    sums={tuple(sum(x*y[j] for x,y in zip(bits,g)) for j in range(2))
          for bits in product(range(2),repeat=4)}
    assert set(labels)<=sums and max(x*x+y*y for x,y in sums)==1
    assert all(any(x==y for y in labels) for x in sums if sum(a*a for a in x)==1)
    # Also enumerate all base vertices and extra subsets for a YES and a NO graph.
    for graph in [[0,4,8],[0,4,11]]:
        tau=eta/(100*(len(graph)+1)**2)
        best=0
        for chosen in product(labels,repeat=3):
            for bits in product(range(2),repeat=len(graph)):
                coords=[list(x) for x in chosen]
                anchor=F(1)
                for u,e in zip(bits,graph):
                    if not u:continue
                    i,j,a,b=edges[e]
                    for z in range(2):
                        coords[i][z]+=tau*p[a][z];coords[j][z]+=tau*p[b][z]
                    anchor-=tau*(2-eta)
                best=max(best,anchor**2+sum(x*x+y*y for x,y in coords))
        assert (best>=4+6*tau*eta)==(graph[-1]==8)
    # For every graph inspect the maximum compatible subset count, including
    # all possible label assignments. For matching extras each shared endpoint
    # contributes its squared incident count to the squared perturbation.
    masks=[sum(1<<e for e,(i,j,a,b) in enumerate(edges) if v[i]==a and v[j]==b)
           for v in product(range(2),repeat=3)]
    for mask in range(1<<12):
        E=bin(mask).count('1')
        tau=eta/(100*(E+1)**2)
        assert 6*tau**2*E**2 < tau*eta/10
        assert 2*tau*eta>12*E*tau*tau
        matching=max(bin(mask & m).count('1') for m in masks)
        assert (matching==3)==any(mask&m==m for m in masks)
    print('B: rational polygon, 2 direct geometric examples and 4,096 tripartite gap checks passed.')

def grid():
    # Enumerate directions and solve each using rational marginal products.
    count=0
    for q,J in [(2,16),(3,14)]:
        for _ in range(12):
            N=(5,6,7)
            M=rng.randint(1,5)
            plans=[[rng.randrange(n+1) for n in N] for i in range(q)]
            raw=[rng.randint(1,9) for i in range(q)]
            def actual(x):
                s=F(0)
                for plan,w in zip(plans,raw):
                    z=F(w,sum(raw))
                    for n,a,b in zip(N,plan,x):
                        z*=F(comb(n-a,b),comb(n,b))
                    s+=z
                return s
            optimum=max(actual(x) for x in allocations(M,3))
            W=0
            for bs in product(range(J+1),repeat=q):
                if max(bs)!=J: continue
                x=[0,0,0]
                def gain(h):
                    z=F(1)
                    for row,b in zip(plans,bs):
                        if b:z*=F(max(0,N[h]-row[h]-x[h]),N[h]-x[h])**(b*b)
                    return z
                for _ in range(M):
                    h=max(range(3),key=gain)
                    x[h]+=1
                W=max(W,actual(x))
                count+=1
            assert W<=optimum and W>=(1-F(4*q,J*J))*optimum
    print('B: checked certificate on 24 instances with',count,'grid directions against exact optima.')

if __name__=='__main__':
    B()
    C()
    geometry()
    grid()
