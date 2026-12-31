"""Deterministic experiments for paper B. Python 3.10+, no dependencies."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from collections import Counter
from math import comb, prod
from random import Random
import time, csv, statistics, pathlib
OUT=pathlib.Path(__file__).resolve().parent/'data'
def write(name,rows):
    with open(OUT/name,'w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def counts(n,m):
    for t in combinations_with_replacement(range(n),m):
        c=Counter(t)
        yield tuple(c[i] for i in range(n))
def reduction():
    rng=Random(731);rows=[]
    for r,m in [(1,2),(2,3),(3,4),(4,5)]:
        for trial in range(8):
            a=[[rng.randint(-4,4) for _ in range(r)] for _ in range(m)]+[[0]*r for _ in range(m)]
            if trial==0:a=[[0]*r for _ in range(2*m)]
            norm=lambda v:sum(j*j for j in v)
            b=list(map(norm,a));P=m+1+max(b)
            c=1000*(r+1)*(m+1)**4*P**4
            T=2*m*c;N=T+c;Z=2*r+F(1,T)
            plans=[[T+sign*v[j] for v in a] for j in range(r) for sign in [1,-1]]+[[T+x for x in b]]
            lut=[[[F(comb(u,h),comb(N,h)) for h in range(m+1)] for u in p] for p in plans]
            best=0; err=0; rep=0;total=0
            for x in counts(2*m,m):
                total+=1
                g=[prod(t[y] for t,y in zip(row,x)) for row in lut]
                S=(sum(g[:-1])+g[-1]/T)*F(N,T)**m
                best=max(best,S)
                if max(x)>1:
                    rep=max(rep,S)
                    assert S<Z
                else:
                    target=norm([sum(i*v[j] for i,v in zip(x,a)) for j in range(r)])
                    err=max(err,abs((S-Z)*T*T-target))
                    assert err<F(1,4)
            optimum=max(norm([sum(i*v[j] for i,v in zip(sel,a)) for j in range(r)]) for sel in product([0,1],repeat=m))
            assert round((best-Z)*T*T)==optimum
            rows.append(dict(r=r,m=m,trial=trial,allocations=total,optimum=optimum,max_scaled_error=float(err),repeat_gap=float((Z-rep)*T*T)))
    write('reduction.csv',rows)
    print('Reduction',len(rows),sum(x['allocations'] for x in rows),max(x['max_scaled_error'] for x in rows),min(x['repeat_gap'] for x in rows))
def grid():
    rng=Random(641);rows=[]
    for q in [2,3]:
        for trial in range(12):
            H=6;M=7
            Ns=[rng.randint(12,36) for _ in range(H)]
            raw=[rng.randint(1,9) for _ in range(q)]
            scans=[[rng.randint(0,n-1) for n in Ns] for i in range(q)]
            table=[[[F(comb(n-s,j),comb(n,j)) for j in range(M+1)] for n,s in zip(Ns,row)] for row in scans]
            def score(x):
                return sum(w*prod(t[z] for t,z in zip(p,x)) for p,w in zip(table,raw))/sum(raw)
            start=time.perf_counter()
            V=max(score(x) for x in counts(H,M))
            elapsed=time.perf_counter()-start
            assert V>0
            # The rational marginal exponents have a common denominator.
            # Cache numerator powers for distinct squared grid coordinates.
            for J in [2,6,12,24]:
                start=time.perf_counter()
                pw=[[[[max(0,n-s-l)**(b*b) for b in range(J+1)] for s in col] for l in range(M)] for n,col in zip(Ns,zip(*scans))]
                candidates=set();directions=0
                for pivot in range(q):
                    axes=[range(J) if i<pivot else [J] if i==pivot else range(J+1) for i in range(q)]
                    for b in product(*axes):
                        directions+=1
                        k=sum(u*u for u in b)
                        x=[0]*H
                        def val(h):
                            l=x[h]
                            return prod(f[u] for f,u in zip(pw[h][l],b)),(Ns[h]-l)**k
                        vals=list(map(val,range(H)))
                        for step in range(M):
                            h=0
                            for i in range(1,H):
                                if vals[i][0]*vals[h][1]>vals[h][0]*vals[i][1]:h=i
                            x[h]+=1
                            if step+1<M:vals[h]=val(h)
                        candidates.add(tuple(x))
                W=max(map(score,candidates))
                timer=time.perf_counter()-start
                assert directions==(J+1)**q-J**q
                assert W<=V and W>=(1-F(4*q,J*J))*V
                rows.append(dict(q=q,trial=trial,J=J,directions=directions,candidates=len(candidates),optimum=str(V),grid=str(W),relative_gap=float(1-W/V),exact=int(W==V),seconds=timer,exhaustive_seconds=elapsed))
            write('grid.csv',rows)
    for q in [2,3]:
        for J in [2,6,12,24]:
            t=[x for x in rows if x['q']==q and x['J']==J]
            print(q,J,t[0]['directions'],sum(x['exact'] for x in t),max(x['relative_gap'] for x in t),[round(statistics.median(x[k] for x in t),5) for k in ('candidates','seconds','exhaustive_seconds')])
if __name__=='__main__':
    reduction();grid()
