"""Exact symbolic checks and finite checks for the informal mathematical argument.

Requires Python 3 and SymPy. Run with assertions enabled.
"""
from math import comb
from sympy import symbols, cancel, expand, sqrt, Rational, limit, oo

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active.")

p, v, k, x, y, n, z, L = symbols("p v k x y n z L")
# In units of C(j,k-2), Pascal gives C(j,k-1), C(j,k) equal to c1, c2.
c1, c2 = v/(k-1), v*(v-1)/(k*(k-1))
dd = ((c2+2*c1+1)*(p**2+L) - 2*(c2+c1)*((p+1)**2+L)
      + c2*((p+2)**2+L))
formula = p**2+L-(4*p+2)*v/(k-1)+2*v*(v-1)/(k*(k-1))
assert cancel(dd-formula) == 0
a = formula.subs({k: 3, L: (p+v+3)**2/4})
a_squares = (5*(p-3*v/5)**2/4 + 2*v**2/15 + v/6 + 3*p/2 + Rational(9,4))
b = p**2+(p+v+4)**2/4-(4*p+2)*v/3
b_squares = 5*(p-v/3)**2/4 + v**2/9 + 4*v/3 + 2*p + 4
assert expand(a-a_squares) == expand(b-b_squares) == 0

def g(t):
    return t*(n-t)**3

u, h = x-y-1, n-x-y
assert expand(g(x-1)+g(y+1)-g(x)-g(y)-u*(u**2+1+3*h*(n+h))) == 0
f = z*(2*z-n)+2-n*(z+Rational(1,2))/4
assert expand(f.subs(z,(4*n-1)/6)-(4*n**2-26*n+148)/72) == 0
m = symbols('m', positive=True)
loss = sqrt(2)*(m**3-(m**2-1)*sqrt(m**2+1))
assert limit(loss/(m/sqrt(2)),m,oo) == 1
assert limit(m**2*loss/(sqrt(2)*m**3),m,oo) == Rational(1,2)
print("PASS symbolic differences, square decompositions, cubic transfer and both limits")

# Pages 6–9. Check the printed identities and the slack in the decimal
# estimates with rationals. The epsilon range includes its upper endpoint.
eps, R, s0, Q, F, count, j = symbols("eps R s0 Q F count j")
center = (1-eps)*s0
scaled = Q + center**2*count - 2*center*(1-eps)*F
error = Q + s0**2*count - 2*s0*F
assert expand(scaled - (1-eps)**2*error - (2*eps-eps**2)*Q) == 0
assert expand(R*(1-R) - 3*(R**2-x**2) - x*(1-x) - (R-x)*(1-4*(R+x))) == 0
assert expand((2*m)*(m**2-j**2) - (m-j)*(m+j)**2 - (m+j)*(m-j)**2) == 0
assert expand((1-2*(j/n))**2 - (1-4*j*(n-j)/n**2)) == 0
emax = Rational(1, 10000)
assert (1-emax)**2/4 >= Rational(4999, 20000)
assert 2*emax*70**2 < 1 <= 2*emax*71**2
assert Rational(1,3) - Rational(2,72) - 2*sqrt(2*emax) >= Rational(27,100)
assert 3*Rational(27,100)*Rational(127,100) + 2*Rational(65,100)**2 - Rational(1,4) >= Rational(155,100)
# The coefficient declines for r >= 3, so test its maximum at 3.
factor = 2*(1-Rational(1,3)+Rational(1,60))/sqrt(3*Rational(155,100))
assert factor < Rational(634,1000)
assert 6*sqrt(emax) + factor < Rational(70,100)
assert sqrt(2-emax)/2 - sqrt(emax)/2 > Rational(702,1000)
assert limit((sqrt(2*eps-eps**2)/2)*(1-sqrt(2*eps-eps**2)/2)/sqrt(eps),eps,0,dir='+') == 1/sqrt(2)
print("PASS scaled score identity, edit costs, cutoff estimates and leading coefficient")

# Check the actual binomial expressions, including values below the cutoff.
for n in range(3,101):
    for r in range(2,n+1):
        z2 = 2*n - n//r - (n+r-1)//r
        assert n <= z2 <= 2*(n-1)
        if r >= 3:
            assert 3*z2 >= 4*n-1
    for k in range(3,n+1):
        # Test both the original centre and the lower endpoint in shifted_phi.
        # At the latter endpoint use 20000 as a common multiplier.
        lower = 4999*n*n
        shifted_b = [(20000*d*d+lower)*comb(n-1-d,k-1) for d in range(n)]
        shifted_f = [(20000*(n-a)**2+lower)*comb(a,k) for a in range(n+1)]
        assert all(x>=y for x,y in zip(shifted_b,shifted_b[1:]))
        assert all(x+z>=2*y for x,y,z in zip(shifted_f,shifted_f[1:],shifted_f[2:]))
        # Original centre L = n^2/4, using 4 as a common multiplier.
        bvals = [(4*d*d+n*n)*comb(n-1-d,k-1) for d in range(n)]
        fvals = [(4*(n-a)**2+n*n)*comb(a,k) for a in range(n+1)]
        assert all(x>=y for x,y in zip(bvals,bvals[1:]))
        for j in range(n-1):
            p, v = n-2-j, j+2-k
            scaled = k*(k-1)*(fvals[j+2]-2*fvals[j+1]+fvals[j])
            rhs = comb(j,k-2)*(k*(k-1)*(4*p*p+n*n)-4*k*(4*p+2)*v+8*v*(v-1))
            assert scaled == rhs and scaled >= 0
print("PASS midpoint and both centre checks for monotonicity and convexity at orders 3..100")
