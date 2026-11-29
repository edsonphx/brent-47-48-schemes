# DPS48: all-orders local-dimension criterion

## Graph and marked coordinates

The marked rational point has 2304 coordinates and 4096 Brent equations.
The exact tangent dimension is 151. The finite certificates in this repository
give local Krull dimension between 143 and 151. The prime-containment argument
in the manuscript gives equality if the all-orders family and arc are established.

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

On the donor cyclic open, if the three normalized slices \(a,b,c\)
commute, checking that \(b^2w,bcw,c^2w\) are in
\(\operatorname{span}(w,aw,a^2w)\) for a cyclic vector \(w\)
suffices for the corresponding matrix identities. An invertible odd
transfer propagates them to the other grade. A complete deterministic
test can use denominator clearing, an injective mixed-radix exponent
map and an integer evaluation base exceeding twice a proven coefficient
height bound. Reduction modulo that base proves that a nonzero
polynomial with bounded coefficients cannot evaluate to zero.

For the compatible receiver-rank divisor in the regular relative pivot
ring, the omitted equations satisfy \(g=h_0e\) if the compatible
source is dense in \(h_0=0\). The nine reference groups must give regular
linear identities \(Qe=0\). A nonzero minor of order 84 at a rational
anchor then gives a unit in the local ring and proves all-orders
vanishing. Modular nonzero minors can certify nonvanishing; modular
zero samples cannot establish the requisite generic zero identities.
The needed full-field donor inputs and divided residual-pullback
matrices are not included in this revision.

Over the generic compatible source, the rank normal can be lifted
to the arc parameter if this residual closure holds. Simple spectral
projectors of the two commuting aggregates then reconstruct rank-one
summands over a formal power series ring after a field extension.
Invertible paired factor bases identify the receiver flattening rank
with the first-mode column rank of the eight actual factors. The
coefficient binding to the original ordered core, the common-total
descent, and preservation of the 32 exterior terms are indispensable.
The two hypotheses of the manuscript's prime-containment theorem
cannot be inferred solely from the graph calculation.

## Verification

For the detailed mathematical derivations, see [spectral residual closure](residual-closure.md), [anchor and normal calculations](anchor.md), and [generic-to-marked transfer](marked-transfer.md). The [verification scope](verification.md) records the exact replay results and remaining certificate obligations.


`python3 certificates/dps48/verify_graph.py`

The checker uses SymPy exact arithmetic for the graph equation and inverse,
nonzero discriminant witness, graph derivative, even and odd reflected-frame
identities, regular marked base, and the regular graph matrix.

The remaining mathematical proof data for an unconditional dimension-151
certificate are the integrated eight-parameter core family and 142 ambient
directions with their differential rank, full coefficient binding and source
dominance, exact donor determinants, the nine-group residual system and the
ordered spectral transport. This supplement does not represent a completed
replay of those data. It makes no assertion about global irreducibility,
global smoothness or the existence of a rational 47-term algorithm.

## Consolidated replay and irreducible image

See [full-chain-audit.md](full-chain-audit.md) and [AUDIT_RECEIPT.sha256](AUDIT_RECEIPT.sha256). All twenty specified computational stages passed. The manuscript includes the regular-local-ring proof of irreducibility of the relative image closure. The receipt does not regenerate every historical cache.
