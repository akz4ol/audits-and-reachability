"""An exact failure of the J=8 direction grid. Three legal one-omission placements."""
from fractions import Fraction
from itertools import product
scores=[(4700,5300),(4500,5499),(4900,5099)]
N=10000
def value(k):
    return Fraction(sum(scores[k]),2*N)
V=max(map(value,range(3)))
for J in (8,16,32,64):
    winners=set()
    for i,j in product(range(J+1),repeat=2):
        if max(i,j)!=J:continue
        powers=[x**(i*i)*y**(j*j) for x,y in scores]
        winners.update(k for k,t in enumerate(powers) if t==max(powers))
    W=max(map(value,winners))
    assert W>=V*(1-Fraction(8,J*J))
    if J==8:
        assert winners=={1,2}
        assert W==Fraction(9999,20000) and V==Fraction(1,2)
    print(J,sorted(winners),W,V,1-W/V)

# Parametric lower bound, exact integral comparisons for all directions.
for J in (2,3,4,5,8,12,16,24,32):
    n=64*J**3
    u=Fraction(1,2);l=u-Fraction(1,2*J);center=(l+u)/2
    scale=1-Fraction(1,16*J**2)
    vectors=[(n*center,n*(1-center)),(n*l*scale,n*(1-l)*scale),(n*u*scale,n*(1-u)*scale)]
    assert all(x.denominator==y.denominator==1 for x,y in vectors)
    for i,j in product(range(J+1),repeat=2):
        if max(i,j)!=J:continue
        powers=[int(x)**(i*i)*int(y)**(j*j) for x,y in vectors]
        assert powers[0]<max(powers[1:])
    print('family',J,'relative gap',1-scale)
