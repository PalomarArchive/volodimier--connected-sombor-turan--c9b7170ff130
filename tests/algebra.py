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

# Check the actual binomial expressions, including values below the cutoff.
for n in range(3,101):
    for r in range(2,n+1):
        z2 = 2*n - n//r - (n+r-1)//r
        assert n <= z2 <= 2*(n-1)
        if r >= 3:
            assert 3*z2 >= 4*n-1
    for k in range(3,n+1):
        # The smallest permissible L = n^2/4, using 4 as a common multiplier.
        bvals = [(4*d*d+n*n)*comb(n-1-d,k-1) for d in range(n)]
        fvals = [(4*(n-a)**2+n*n)*comb(a,k) for a in range(n+1)]
        assert all(x>=y for x,y in zip(bvals,bvals[1:]))
        for j in range(n-1):
            p, v = n-2-j, j+2-k
            scaled = k*(k-1)*(fvals[j+2]-2*fvals[j+1]+fvals[j])
            rhs = comb(j,k-2)*(k*(k-1)*(4*p*p+n*n)-4*k*(4*p+2)*v+8*v*(v-1))
            assert scaled == rhs and scaled >= 0
print("PASS midpoint, monotonicity and discrete convexity for all orders 3..100")
