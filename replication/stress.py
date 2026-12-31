from audits import F, Random, counts, prod, comb, write
from statistics import median
def run():
    rows=[];gen=Random(887)
    for i in range(200):
        n=24;H=4;M=8
        plans=[[gen.randint(4,10) for _ in range(H)] for _ in range(2)]
        raw=[gen.randint(1,19) for _ in range(2)]
        # Independent exact optimizer for a given direction: evaluate powered
        # products across all possible worlds, avoiding any greedy choice.
        worlds=list(counts(H,M))
        scores=[tuple(prod(F(comb(n-s,x),comb(n,x)) for x,s in zip(d,p)) for p in plans) for d in worlds]
        # Prune by coordinate dominance for strictly positive directions.
        order=sorted(set(scores), reverse=True); front=[]
        for a,b in order:
            if not front or b>front[-1][1]:front.append((a,b))
        def value(v):return sum(x*y for x,y in zip(v,raw))/sum(raw)
        V=max(map(value,scores))
        for J in (1,2,4,8,12,16):
            chosen=[]
            for a,b in [(J,j) for j in range(J+1)]+[(j,J) for j in range(J)]:
                # Tie-breaking by earliest available marginal as in other runs.
                x=[0]*H
                for _ in range(M):
                    h=max(range(H),key=lambda h:prod(F(n-p[h]-x[h],n-x[h])**(y*y) for p,y in zip(plans,(a,b))))
                    x[h]+=1
                v=scores[worlds.index(tuple(x))]
                def power(v):return v[0]**(a*a)*v[1]**(b*b)
                assert power(v)==max(map(power,front))
                chosen.append(value(v))
            W=max(chosen)
            assert W<=V and W>=V*(1-F(8,J*J))
            rows.append(dict(i=i,J=J,exact=int(V==W),error=float(1-W/V),value=str(V),lower=str(W)))
    write('stress.csv',rows)
    for j in [1,2,4,8,12,16]:
        sub=[r for r in rows if r['J']==j]
        print(j,sum(x['exact'] for x in sub),max(x['error'] for x in sub),sum(x['error'] for x in sub)/len(sub))
if __name__=='__main__':run()
