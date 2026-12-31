"""Checks integer rounding and the actual audit threshold on colored graphs.
Selects the best distinct allocation through exhaustive integer-vector search.
It does not enumerate every duplicated or dummy-padded audit allocation.
"""
from fractions import Fraction as F
from itertools import combinations,product
from math import ceil, floor
from audits import write
def run():
    k=3;n=2;r=7
    edges=[(i,j,a,b) for i,j in combinations(range(3),2) for a,b in product(range(2),repeat=2)]
    points=[(F(15,17),F(8,17)),(F(3,5),F(4,5))]
    cycle=points+[(-x,-y) for x,y in points]
    eta=F(1,32);rows=[]
    # Fixed collection of sparse YES/NO graphs. Include all single-edge changes
    # of one triangle, all 8 minimally positive instances and the empty graph.
    triangles=[sum(1<<e for e,(i,j,a,b) in enumerate(edges) if (v[i],v[j])==(a,b)) for v in product(range(2),repeat=3)]
    tests={0,*triangles,*(triangles[0]^(1<<e) for e in range(12))}
    for mask in sorted(tests):
        yes=any(mask&t==t for t in triangles)
        E=mask.bit_count();tau=eta/(100*(E+1)**2)
        cols=[]
        for c in range(3):
            for i in range(2):
                for s in (-1,1):
                    a=[0]*r
                    a[2*c:2*c+2]=[s*(y-x)/2 for x,y in zip(cycle[i],cycle[i+1])]
                    cols.append(a)
        cols.append([0]*6+[1])
        for t,(i,j,a,b) in enumerate(edges):
            if not mask>>t&1:continue
            col=[0]*r
            col[2*i:2*i+2]=points[a];col[2*j:2*j+2]=points[b]
            col[-1]=eta-2
            cols.append([tau*v for v in col])
        active=len(cols)
        # The formal graph has one slot per signed label pair and color pair.
        # Omit identically zero columns only for the search. Restore them for the audit.
        m=1+2*k*n+4*n*n*3
        assert active==13+E
        Y=4+6*tau*eta;U=4+4*tau*eta+tau*eta/10
        D=640000*(r+1)*(m+1)**2*(E+1)**2*n**4;K=ceil(D*D*(Y+U)/2)
        A=[[floor(x*D) for x in a] for a in cols]
        # Enumerate all 2^active nonzero-column subsets in Gray order, no convexity shortcut.
        norm=best=arg=old=0;v=[0]*r
        for h in range(1,1<<active):
            bits=h^(h>>1)
            j=(old^bits).bit_length()-1
            s=1 if bits>>j&1 else -1
            for i,z in enumerate(A[j]):
                norm+=z*(2*s*v[i]+z);v[i]+=s*z
            if norm>best:best=norm;arg=bits
            old=bits
        assert (best>=K)==yes
        P=m+1+r*(2*D+1)**2
        c=1000*(r+1)*(m+1)**4*P**4
        T=2*m*c;N=T+c;Z=2*r+F(1,T)
        def calc(X):
            # Independent exact products for zero/one omissions per family.
            from math import prod
            S=sum(prod(T+s*a[j] for a in X) for s in (-1,1) for j in range(r))
            S+=F(prod(T+sum(z*z for z in a) for a in X),T)
            return S/(Z*N**m)
        X=[a if arg>>j&1 else [0]*r for j,a in enumerate(A)]
        X.extend([[0]*r for _ in range(m-active)])
        assert len(X)==m
        prob=calc(X);threshold=(Z+F(2*K-1,2*T*T))/(Z*F(N,T)**m)
        gap=F(1,4*T*T)/(Z*F(N,T)**m)
        assert (prob>threshold)==yes and abs(prob-threshold)>=gap
        rows.append(dict(mask=mask,yes=int(yes),m=m,active=active,subsets=2**active,target=K,integer_optimum=best,margin_over_bound=float(abs(prob-threshold)/gap)))
    write('bridge.csv',rows)
    print('graphs',len(rows),'yes',sum(row['yes'] for row in rows),'subsets',sum(row['subsets'] for row in rows))
if __name__=='__main__':run()
