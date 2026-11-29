# DPS48: exact local dimension 151

## Graph and marked coordinates

The marked rational point has 2304 coordinates and 4096 Brent equations.
Its exact local Krull and tangent dimensions are both 151 in characteristic zero.
See the [final manuscript proof](final-proof.tex) and [full-chain audit](AUDIT.md).
The graph calculations below are an independent part of the proof.

Set
\[
q_0=(A+T)^2,\quad K_0=(A+1)(A+T^2),\quad
F=((T+1)z+2T)((T+1)z+2),
\]
\[
g_1=q_0^2zF-4TK_0q_0zy(z+2),\quad
g_0=4TK_0q_0zy(z+2)-16AT^2K_0y^2(z+2).
\]
The graph relation is \(cg_1+g_0=0\), with
\(a=2A/(1+A), b=A(1+rs)/(1+A), q=2ATs/(r(1+A))\).
The birational graph-fiber equation is
\[
Y_*^2=z(z+2)[z(z+2)(1-c)^2+4AcF/K_0],\quad
Y_*=8AT(z+2)y/q_0-z(1-c)(z+2).
\]
The inverse solves linearly for \(y\). At
\((A,T,c)=(3,5,-2275/5696)\) the quartic is squarefree and of degree four.
The generic graph fiber is consequently geometrically integral.
At \(z=-6,y=-5/2\), the exact graph derivative at fixed \(c\)
is \(dy/dz=3995/10563\).

Use \(s=tr,z=-2+v^2k,y=(z+1)/v\). The apparent Laurent singularity
cancels in \(c=-g_0/g_1\). At
\((A,T,t,r,v,k)=(1,1,1,1,0,-2)\) the resulting denominator is
\(-128\); the Jacobian determinant of the map to
\((a,b,c,r,q,v)\) is \(1/8\).
The two graded graph blocks are \(Y_e=zP+yQ\) and
\(Y_o=Y_e\circ H/(z+1)\), where the explicit two-square matrices
\(P,Q,H\) are defined in the checker and \(\circ\) denotes entrywise
multiplication. The entries of \(L=v\operatorname{diag}(Y_e,Y_o)\)
are regular at the mark, with
\(L(p)=\operatorname{diag}(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix},I_2)\)
and determinant one.

## Reflected-frame calculation

For \(B=QY_e^{-1}\), write \(h=\operatorname{tr}B,d=\det B\).
Set \(D=4d(z+1)^2-h^2z(z+2)\), \(\alpha=-2d(z+1)(z+2)/D\),
\(\beta=hz(z+2)/D\) and \(W_e=-(z+2)I/z+(z+2)hB/(dz)\).
Cayley--Hamilton gives
\[
((1+\alpha)I+\beta B)(I-W_e)=I.
\]
The odd inverse follows by adjugation and an exact polynomial
divisibility modulo the graph relation; both identities are checked
in the script.

For \(Y=\operatorname{diag}(Y_e,Y_o)\) and an invertible receiving
frame \(V\), the common first-mode transformation is
\[
K=\begin{pmatrix}I&-Y\\0&V^{-1}Y\end{pmatrix},\qquad
K^{-1}=\begin{pmatrix}I&V\\0&Y^{-1}V\end{pmatrix}.
\]
This is a universal block identity. The generic transformation need
not remain invertible at the mark, where the regular coordinates
above are used instead.

## Residual closure and ordered transfer

The actual relative anchor has ruling parameter u=1. The 172-pivot ring is
regular of dimension ten, and its rank-four receiver divisor has dimension
nine. The compatible source dominates that divisor. The exact spectral
identities give Qe=0 for g=he, and the unit minor of order 84 forces g=0.
The irreducible image closure C strictly contains the eight-dimensional
compatible image B, whose direct boundary contains the DPS48 mark. Ordered
etale spectral recovery preserves the resulting core dimension nine, and
the formal ambient reduction adjoins 142 free variables.

The historical derivations retain the scope of their incremental checks.
The [final proof](final-proof.tex) supersedes the intermediate conditional
formulations.

## Verification

Read [AUDIT.md](AUDIT.md) for the full-chain replay. All twenty stages
returned exit code zero, including the three generic donor determinants.
The twelve separate input archives are pinned in [ARCHIVES.sha256](ARCHIVES.sha256).
The [audit receipt](AUDIT_RECEIPT.sha256) and [log archive](audit-receipts.zip)
record the completed run. The graph-only independent entry point remains
`python3 certificates/dps48/verify_graph.py`.

This is a computer-assisted proof, not a proof-assistant formalization or
a claim of global smoothness or a rational 47-term algorithm.
