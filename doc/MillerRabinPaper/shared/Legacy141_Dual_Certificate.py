"""Section 141: exact EP2 upper bound, including the entire real axis.

The rational 17-step function is fixed input.  All acceptance below uses
integers or Fraction; no numerical optimizer or floating-point test is used.
The consequence concerns the explicitly stated fixed-kernel method class.
"""
from fractions import Fraction as F
from math import factorial

D = 3*10**24
K = 2000
R = 20
NSTEPS = K*R
DATA = [
    ('21/20', '1/3'),
    ('53/50', '-546833473147/1000000000000'),
    ('31/25', '-101567017401/125000000000'),
    ('39/25', '18681132729/100000000000'),
    ('187/100', '4288455429/250000000000'),
    ('47/25', '-4045673427/1000000000000'),
    ('227/100', '-35722911837/1000000000000'),
    ('57/25', '9527532729/500000000000'),
    ('66/25', '20692989793/1000000000000'),
    ('77/25', '-1546108753/250000000000'),
    ('309/100', '-4681853047/1000000000000'),
    ('18/5', '1681428529/1000000000000'),
    ('361/100', '261339639/500000000000'),
    ('101/25', '-368819371/500000000000'),
    ('443/100', '316272353/1000000000000'),
    ('237/50', '-129440151/1000000000000'),
    ('99/20', '36847989/1000000000000'),
]
ends = [F(t) for t,c in DATA]
eta = [F(c) for t,c in DATA]

def exp_bounds(x):
    assert 0 <= x <= 5
    lo = sum((x**j/factorial(j) for j in range(101)), F(0))
    hi = lo+x**101/factorial(101)/(1-x/102)
    return lo,hi

def scale_interval(v,c):
    vv = [c*v[0],c*v[1]]
    return min(vv),max(vv)

def floorD(x):
    return x.numerator*D//x.denominator

def trig_interval(x,sine=False):
    assert 0 <= x <= F(1,100)
    if sine:
        s = sum(((-1)**j*x**(2*j+1)/factorial(2*j+1)
                 for j in range(11)), F(0))
        t = -x**23/factorial(23)
    else:
        s = sum(((-1)**j*x**(2*j)/factorial(2*j)
                 for j in range(11)), F(0))
        t = -x**22/factorial(22)
    return s+t,s

COUNT = 0
def check(label,condition):
    global COUNT
    assert condition,label
    COUNT += 1
    print('PASS:',label,flush=True)

check('17 ordered rational steps satisfy the exact EP2 box constraints',
      len(DATA)==17 and all(0<t<5 for t in ends)
      and all(ends[j]<ends[j+1] for j in range(len(ends)-1))
      and eta[0]==F(1,3) and all(-1<=c<=F(1,3) for c in eta))

amp = []
ampD = []
rot = []
for j,t in enumerate(ends):
    c = (eta[j+1] if j+1<len(eta) else F(0))-eta[j]
    v = scale_interval(exp_bounds(t),c)
    amp.append(v)
    ai = floorD(v[0])
    ampD.append(ai)
    co = trig_interval(t/K)
    si = scale_interval(trig_interval(t/K,True),-1)
    cr,ci = floorD(co[0]),floorD(si[0])
    rot.append((cr,ci))
    assert v[1]-F(ai,D)<F(2,D)
    assert co[1]-F(cr,D)<F(2,D)
    assert si[1]-F(ci,D)<F(2,D)
check('Taylor bounds enclose every amplitude and rotation within two units',True)

absamp = F(4,3)+sum((max(abs(v[0]),abs(v[1])) for v in amp),F(0))
check('the total exponential jump amplitude is less than11',absamp<11)

# A complex rotation differs in norm from the exact unit rotation by <3/D.
# Integer rounding of one update has norm <2/D.  Hence
# E_(k+1) <= (1+3/D) E_k+5/D, giving E_k<16*NSTEPS/D here.
E = F(16*NSTEPS,D)
check('all40000 rotations have a rigorous accumulated error',
      F(3*NSTEPS,D)<F(1,2) and 1/(1-F(3*NSTEPS,D))<2)
num_error = 11*E+2*len(DATA)/F(D)*(1+E)
check('the induced squared-modulus error is less than1e-12',
      num_error<F(1,10**15)
      and 8*12*F(1,10**15)+4*F(1,10**30)<F(1,10**12))

state = [(D,0) for _ in ends]
constant = (F(4,3)*D).numerator
assert F(4,3)*D==constant
best_num,best_den,where = 0,1,0
D4 = D**4
capgrid = F('1.646069')
for k in range(NSTEPS+1):
    re = constant*D+sum(c*st[0] for c,st in zip(ampD,state))
    im = sum(c*st[1] for c,st in zip(ampD,state))
    value,den = re*re+im*im,K*K+k*k
    if value*best_den>best_num*den:
        best_num,best_den,where = value,den,k
    if k<NSTEPS:
        state = [((cr*x-ci*y)//D,(cr*y+ci*x)//D)
                 for (x,y),(cr,ci) in zip(state,rot)]
maximum = F(4*K*K*best_num,D4*best_den)+F(1,10**12)
check('all40001 grid points have squared modulus below1.646069',
      maximum<capgrid)

# g^(j) is bounded by twice the j-th absolute moment of the real
# transform-side profile.  The negative half-line contributes j!.
# Integral exp(u)u^j du = exp(u) sum_{i=0}^j (-1)^(j-i) j!/i! u^i.
def antiderivative_poly(j,x):
    return sum((F((-1)**(j-i)*factorial(j),factorial(i))*x**i
                for i in range(j+1)),F(0))

moment_upper = []
for j in range(3):
    total = F(factorial(j))
    left = F(0)
    for right,c in zip(ends,eta):
        hi = scale_interval(exp_bounds(right),antiderivative_poly(j,right))
        lo = scale_interval(exp_bounds(left),antiderivative_poly(j,left))
        total += abs(c)*(hi[1]-lo[0])
        left = right
    moment_upper.append(2*total)
check('global derivative bounds are |g|<6, |g prime|<7, |g second|<12',
      moment_upper[0]<6 and moment_upper[1]<7 and moment_upper[2]<12)
second = 2*(7**2+6*12)
cap = F(1283,1000)
check('second-derivative interpolation covers the entire interval[0,20]',
      second==242 and capgrid+F(second,8*K*K)<cap**2)
check('the analytic jump-amplitude bound covers all |y|>=20',
      4*absamp**2/(1+R*R)<cap**2)

barrier = F(4,9)/cap**2
check('the fixed-method coefficient lower bound strictly exceeds27/100',
      barrier==F(4000000,14814801) and
      4*10**8-27*14814801==373 and barrier>F(27,100))

print('ALL',COUNT,'SECTION-141 DUAL CHECKS PASSED')
print('GRID MAX UPPER',F((maximum*10**15).__ceil__(),10**15),'AT',F(where,K))
print('INTERPOLATION UPPER',capgrid+F(second,8*K*K))
print('MOMENT UPPERS',*[F((v*10**12).__ceil__(),10**12) for v in moment_upper])
print('EP1 UPPER',cap,'COEFFICIENT LOWER',barrier)
