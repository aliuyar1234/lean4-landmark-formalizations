# Re-implements (by hand, in Python) the group G defined in ../lean/arxiv-2505.03976.lean,
# G = Heis(M_2(F_3)) semidirect H, and writes four random elements as permutations of Heis
# (243 points, action m -> n * act(h)(m)) to the JSON file given as argument.
# Usage: python3 lean_group_action.py leangens.json && gap -q -b isomorphism.g
# isomorphism.g checks that these generate a group of order 11664 (so the action is faithful)
# isomorphic to the permutation group of generators.json.
import itertools, random, json, sys
F=3
def mmul(X,Y):
    a,b,c,d=X; e,f,g,h=Y
    return ((a*e+b*g)%F,(a*f+b*h)%F,(c*e+d*g)%F,(c*f+d*h)%F)
def mneg(X): return tuple((-x)%F for x in X)
def madd(X,Y): return tuple((x+y)%F for x,y in zip(X,Y))
def det(X): return (X[0]*X[3]-X[1]*X[2])%F
B=(1,1,1,2)
SL2=[X for X in itertools.product(range(3),repeat=4) if det(X)==1]
assert len(SL2)==24
def omega(X,Y): return (X[0]*Y[2]-X[2]*Y[0]+(X[1]*Y[3]-X[3]*Y[1]))%F
def twist(b,X): return mmul(X,B) if b else X
def act(h,n):
    A,b=h; z,X=n
    return ((-z)%F if b else z, twist(b, mmul(A,X)))
def nmul(v,w): return ((v[0]+w[0]+omega(v[1],w[1]))%F, madd(v[1],w[1]))
Heis=[(z,X) for z in range(3) for X in itertools.product(range(3),repeat=4)]
idx={n:i for i,n in enumerate(Heis)}
H=[(A,b) for A in SL2 for b in (False,True)]
random.seed(1)
gens=[]
for _ in range(4):
    n=random.choice(Heis); h=random.choice(H)
    perm=[idx[nmul(n,act(h,m))] for m in Heis]
    gens.append([p+1 for p in perm])
json.dump(gens,open(sys.argv[1],'w'))
