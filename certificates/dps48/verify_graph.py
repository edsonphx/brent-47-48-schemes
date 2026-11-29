#!/usr/bin/env python3
"""Exact graph-chart and reflected-frame checks, not a full dimension certificate."""
import sympy as s
A,T,z,y,c=s.symbols('A T z y c')
q=(A+T)**2
K=(A+1)*(A+T*T)
f=((T+1)*z+2*T)*((T+1)*z+2)
g1=q*q*z*f-4*T*K*q*z*y*(z+2)
g0=4*T*K*q*z*y*(z+2)-16*A*T*T*K*y*y*(z+2)
Ydisc=8*A*T*(z+2)*y/q-z*(1-c)*(z+2)
Delta=z*(z+2)*(z*(z+2)*(1-c)**2+4*A*c*f/K)
assert s.cancel(Ydisc**2-Delta+4*A*(z+2)*(c*g1+g0)/(K*q*q))==0
assert s.cancel((Ydisc+z*(1-c)*(z+2))*q/(8*A*T*(z+2))-y)==0
pt={A:3,T:5,z:-6,y:s.Rational(-5,2)}
cgraph=s.cancel(-g0/g1)
c0=cgraph.subs(pt)
assert c0==s.Rational(-2275,5696)
D=s.Poly(Delta.subs({A:3,T:5,c:c0}),z)
assert D.degree()==4 and D.gcd(D.diff()).degree()==0
cz,cy=[s.diff(cgraph,x).subs(pt) for x in (z,y)]
assert cz!=0 and cy!=0 and s.cancel(-cz/cy)==s.Rational(3995,10563)
print('PASS graph equation, inverse, geometric integrality witness and graph derivative')
P=s.Matrix([[(A-T)*(c-1)/(2*T),(A+T*T)*(T+1)/(2*T*(A+1))], [c*(T+1)/(2*T),0]])
Q=s.Matrix([[2*A*(A-T)/q,-2*A*(A+T*T)*(T+1)/((A+1)*q)],[2*A*(T+1)/q,2*(A-T)*(A+T*T)/((A+1)*q)]])
Had=s.Matrix([[(A+T)/(A-T),-(T-1)/(T+1)],[-(T-1)/(T+1),(A+T)/(A-T)]])
Y=z*P+y*Q
Qo=Q.multiply_elementwise(Had)
Yo=Y.multiply_elementwise(Had)
I=s.eye(2)
h,d=s.symbols('h d')
den=4*d*(z+1)**2-h*h*z*(z+2)
a=-2*d*(z+1)*(z+2)/den
b=h*z*(z+2)/den
B=s.Matrix([[0,-d],[1,h]])
V=(1+a)*I+b*B
We=-(z+2)/z*I+(z+2)*h/(d*z)*B
assert all(s.cancel(x)==0 for x in V*(I-We)-I)
assert s.cancel(We.det()-((z+2)/z)**2)==0
R=s.factor(s.trace(Y*Q.adjugate())/Q.det())
Ro=s.factor(s.trace(Yo*Qo.adjugate())/Qo.det())
d0=s.factor(Q.det()/Y.det())
do=s.factor(Qo.det()/Yo.det())
ho=s.factor(Ro*do)
num,_=s.fraction(s.factor(-R*d0*z/(z+1)+(z+1)*(-2*ho+(z+2)*R*do)))
assert s.rem(s.Poly(num,c),s.Poly(c*g1+g0,c)).is_zero
Bo=s.Matrix(s.MatrixSymbol('Bo',2,2))
kappa=d*z*z*(z+1)/den
N=(1+a+h*b)*I-(z+1)*b*Bo
Wo=(z+2)/z*I-(z+2)*h/(d*z)*Bo
assert all(s.cancel(x)==0 for x in N+kappa*(I-Wo))
print('PASS reflected even and odd inverse identities')
v,k,t,r=s.symbols('v k t r')
z0=-2+v*v*k
F=((T+1)*z0+2*T)*((T+1)*z0+2)
g1r=q*q*z0*F-4*T*K*q*z0*(z0+1)*v*k
g0r=4*T*K*q*z0*(z0+1)*v*k-16*A*T*T*K*(z0+1)**2*k
cr=-g0r/g1r
assert s.cancel(cgraph.subs({z:z0,y:(z0+1)/v})-cr)==0
mark={A:1,T:1,t:1,r:1,v:0,k:-2}
assert g1r.subs(mark)==-128 and cr.subs(mark)==1
base=s.Matrix([2*A/(1+A),A*(1+t*r*r)/(1+A),cr,r,2*A*T*t/(1+A),v])
assert list(base.subs(mark))==[1,1,1,1,1,0]
assert base.jacobian([A,T,t,r,v,k]).subs(mark).det()==s.Rational(1,8)
Le=v*z0*P+(z0+1)*Q
Lo=Le.multiply_elementwise(Had)/(z0+1)
L=s.diag(Le,Lo).applyfunc(lambda x:s.cancel(s.cancel(x).subs(c,cr)))
assert all(s.fraction(x)[1].subs(mark)!=0 for x in L)
assert L.subs(mark)==s.diag(s.Matrix([[0,1],[-1,0]]),I)
assert L.subs(mark).det()==1
print('PASS regular marked chart, base differential, and invertible graph matrix')
