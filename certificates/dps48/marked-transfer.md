# Generic-to-marked dimension transfer

> **Scope.** This is a mathematical construction with explicit computational hypotheses, not a standalone certificate of the dimension-151 theorem. The public checkout verifies the original tangent bound and the graph-chart identities. The separate numerical coefficient tables and checkers are necessary to verify the remaining hypotheses. A reported successful calculation is not a replacement for its inputs, proof, and verifier. See [verification scope](verification.md).

## Required auxiliary lemmas

The argument uses: (i) a compatible receiving family in the regular marked aggregate chart, including nonlinear cross and odd compatibility and the integral cubic boundary; (ii) its corrected differential rank and the 142-dimensional ambient transport, with rank-four receiver; (iii) common-total descent, full-field coefficient binding, and dominance of the relative source; (iv) the exact residual pullback and spectral identities of [relative residual closure](residual-closure.md), with the anchor units in [anchor and normal calculations](anchor.md). These are the substantive hypotheses to verify; the graph computation alone does not prove them.

## 1. Exact full-field bridge from original marked source

Write a,b,c,r,q for the five original regular aggregate construction base variables, and A,T,s,r,z,y for the generic coordinates. The independent verifier `verify_marked_base.py` binds the actual original `regular_tensor.json` tensor to the actual `source.json` and `graph.json` over the function field. The substitutions are

    a=2A/(1+A), b=A(1+rs)/(1+A), q=2ATs/(r(1+A)).

The 256 raw T0 entries, including structural zeros, are compared by exact polynomial cross multiplication with c independent. The common repeated diagonal left factor is G=diag(A+1,1,(A+1)(s+r),T(A+1)(s+r)) in each grade. The common right factor is C^-1 G^-1, C=diag(1,1,c,c) repeated. Conjugation by the fixed sign matrix J=diag(1,1,1,1,1,1,-1,-1) gives the reflected ruling construction/pencil and normal chart paired physical gauge. The independent regular pivot construction audit and `bind_source.py` identify the paired source with the actual spectral residual calculation polynomial input, including the 16 nonzero row/column factors. The graph shift check uses the actual graph-plane construction graph blocks Y_e=zP+yQ, Y_o=Y_e Had/(z+1) (entrywise product). The 32 potentially nonzero entries of Y*T1 and the 224 structural zeros agree over the graph field, by exact reduction of the cleared numerator modulo c*g1+g0. Here

    q0=(A+T)^2, K0=(A+1)(A+T^2),
    F(z)=((T+1)z+2T)((T+1)z+2),
    g1=q0^2 z F(z)-4 T K0 q0 z y(z+2),
    g0=4 T K0 q0 z y(z+2)-16 A T^2 K0 y^2(z+2),
    c=-g0/g1.

Both comparisons are polynomial identities, not generic inference from an anchor. Let bars denote the common gauge applied to the original tensor slices, absorbing the nonzero constant scaling if necessary. Then exactly

    Hbase=bar(T0), EE=Y bar(T1), M=Hbase-EE.

### Regular base at the marked point

Set s=tr, z=-2+v^2 k, y=(z+1)/v. On this chart the polynomials defining c are exactly

    g1=q0^2 z F(z)-4 T K0 q0 z(z+1)vk,
    g0=4 T K0 q0 z(z+1)vk-16 A T^2 K0 (z+1)^2 k.

There is no remaining negative power of v. At (A,T,t,r,v,k)=(1,1,1,1,0,-2), g1=-128 and c=1. The marked map to (a,b,c,r,q,v) has Jacobian

    [1/2 0  0   0 0  0  ]
    [1/2 0  1/2 1 0  0  ]
    [0   0  0   0 0 -1/2]
    [0   0  0   1 0  0  ]
    [1/2 1  1   0 0  0  ]
    [0   0  0   0 1  0  ],

of determinant 1/8. On the r^2 chart the corresponding determinant is 1/16 (the étale sign cover chooses r=1). The earlier regular graph table determinant 1/4 uses b instead of t. These are different coordinate conventions, not inconsistent values.

`verify_marked_graph.py` independently checks the eight rational entries of L=vY against the original regular graph table regular table over the entire field. All denominators of the reduced entries are units at the mark, and

    L(p)=diag([[0,1],[-1,0]], I2), det L(p)=1.

This establishes an actual regular marked chart, not an assumption that generic denominators remain units. In particular the singular y, Y and reflected gauge are used only away from v=0.

## 2. The root-free receiving chart receiver lies in the original regular aggregate construction affine spaces generically

Use the reflected ruling construction reflected reference R obtained by the graph involution and the invertible graded slice change Jg. Write Y' for the reflected graph and Wg=Y'Y^-1 in the two slice-grade blocks. The graph relation and reflection identities in `verify_vertex_bridge.py` and `the coefficient-provenance comparison (not included)` give Ve=(I-We)^-1 and Vo=(I-Wo)^-1 for the actual pencil and normal chart even/odd inverse numerators. This is an exact algebraic identity (Cayley-Hamilton in the even block, and the odd determinant relation modulo the graph cubic), not merely the values of the vertex at q. Put V=diag(Ve Jg, Vo Jg). Since EE'=Y'bar(T1)=Wg EE and Hbase=M+EE, the actual reflected R satisfies

    V R = EE + diag(Ve,Vo) M.

The two-root coordinate relation is checked for arbitrary lambda,mu and a,b:

    c_root=a+lambda b, d_root=a+mu b,
    (mu c_root-lambda d_root)/(mu-lambda)=a,
    (mu^2 c_root-lambda^2 d_root)/(mu-lambda)=a(lambda+mu)+b lambda mu,
    (d_root-c_root)/(mu-lambda)=b.

With X=M0 M1^-1 and Q(X)=X^2-cg X-A, S=Q+u(p0 I-p1 X), the two-root factorization of S is (X+lambda I)(X+mu I). Thus U_lambda=S^-1 Q (X+mu I) M1 and U_mu=S^-1 Q (X+lambda I) M1. Substituting the three identities above gives exactly the root-free receiving chart even perturbations Lr(a M0+m M1), Lr(b M0-a M1), where Lr=Q S^-1 and m=a(lambda+mu)+b lambda mu. The odd correction uses the same recorded four eta slots; the nine exact provenance comparisons in `the coefficient-provenance comparison (not included)` include all four slots, the adjugate input and both source tables. Hence the root-free receiving chart receiving pencil Hrec is the compatible receiving-family lemma receiving family, with the same determinant cubic and odd map, not a new rational-point-fitted family.

On the generic simple donor open, the even normalized donor space is K[X] and the odd space K[X]Y3 (compatible receiving-family lemma section 6, from the four independent short words, separability and the invertible odd operator). Multiplication by Lr and every grade-preserving scalar slice change preserves these spaces. It follows from the vertex identity and Hbase=M+EE that V Hrec-Hbase lies in the appropriate donor spaces, grade by grade. Transform back by the common gauge and L^-1 to set Hbar=L^-1 gauge^-1(V Hrec), Hbar0=L^-1 T0, Delta=Hbar-Hbar0. The original donor P=T1-v Hbar0 is carried by the common gauge to -Y^-1 M, so Delta is in precisely the original regular aggregate construction donor affine directions. This verifies the generic affine-space binding, not merely the four memberships at the spectral residual calculation rational point.

The original aggregate pair is

    G0=(L Hbar,v Hbar), G1=(-L Delta,P-v Delta), G0+G1=(T0,T1).

In the common gauge use the invertible first-mode change

    K=[[I,-Y],[0,V^-1 Y]], K^-1=[[I,V],[0,Y^-1 V]].

It sends the pair to (0,Hrec), (M,E0-Hrec), where E0=V^-1 EE. Indeed the first block of G0 becomes zero because L=vY; the second becomes V^-1 gauge(L Hbar)=Hrec. The first block of the total becomes Hbase-EE=M and the second V^-1 EE. Therefore the second aggregate follows by subtraction. This identity is universal, and both inverse identities were checked in a free noncommutative algebra. The independent rational replay also matches all 1024 aggregate entries at the actual spectral residual calculation source and the four affine-space memberships there. Its K determinant is nonzero. Thus the generic source and the actual regular marked construction have the same ordered core up to invertible mode gauges; none of K's potentially singular factors must be inverted at p.

## 3. Component selection and the relative-to-absolute source map

We give the geometric argument explicitly rather than treating H1 as an extra source assumption. Use the proven graph-plane construction/reflected ruling construction/compatible receiving-family lemma compatibility and the common regular pivot construction recovery and six-pivot construction. Their exact replays include marked determinants -2^-38 and 3*2^-60, the four compatible receiving-family lemma characteristic-zero odd identities, and the 448-column coefficient minors. Their auxiliary polynomial/theorem dependencies remain the named recorded lemmas, not new conjectures.

First, the generic receiving cubic is geometrically integral. graph-plane construction identifies the graph boundary cubic with a genus-one curve. At u=0, reflected ruling construction identifies the receiving cubic with that cubic by an invertible affine coordinate change over the ruling-root field, with degree exactly three. The locus of reducible degree-three homogeneous forms over an algebraic closure is closed: it is the image of the projective multiplication maps for degree splits (1,2). Homogenizing preserves degree here, so a geometrically reducible generic cubic would specialize to a reducible homogeneous cubic on this full-degree boundary. This contradicts the geometrically integral boundary (its homogenization has no component at infinity). Thus the receiving cubic is geometrically integral over the generic ruling field. The root-free (a,b) coordinates differ by an invertible linear change after the finite simple-root extension, so the conclusion holds there too.

For the compatible receiving-family lemma image over the generic six-dimensional base, u is determined by the nonzero even displacement: the spaces Lr(u)span{I,X} have pairwise trivial intersections by the degree-four minimal polynomial and coprimality of the distinct monic S_u. At fixed u the two root coordinates are injective in the two receiving slices. The image therefore has relative dimension two. Its closure contains the actual generic diagonal by the regular boundary and primitive cubic specialization (compatible receiving-family lemma section 6). It lies in the regular pivot construction common regular relative pivot chart by section 2 and the uniqueness of the odd recovery. The two-dimensional local pivot ring at the generic diagonal is a regular local domain. A closed reduced subgerm of dimension two in it must equal the whole germ. Thus the compatible surface closure contains the germ of the integral graph curve through that diagonal and hence its full irreducible closure, including the generic zero section. No coefficient test at a remote point is used to infer this statement.

Take its closure over the regular marked base of section 1. Every polynomial relation vanishing on the generic zero section vanishes on the regular zero section, by the injection of its domain into its fraction field. In particular the closure contains the marked zero point. Its dimension is 6+2=8. The common recovery and pivot are marked units (regular pivot construction), so the marked local pivot ring is regular of dimension eight, and the same equal-dimension argument shows that the closure contains the entire marked pivot germ. This supplies the same integrated marked source as compatible receiving-family lemma, with a direct, full-field root-free receiving chart bridge. In particular the root-free receiving chart source dominates it. The simple-spectrum ordered spectral cover can be taken on the branch through the actual marked factor tuple: the cover is étale there and its projection is dominant on the irreducible marked germ. This does not require any globally rational ordering of eigenvalues.

### The graph fiber and relative source

The common-total descent/fixed-total plane calculation exact five-modulus descent uses m=(A,T,s,r,c). `verify_component.py` proves independently that the full graph equation has the birational form

    Ydisc=8 A T (z+2)y/q0-z(1-c)(z+2),
    Ydisc^2=z(z+2)[z(z+2)(1-c)^2+4 A c F(z)/K0].

The inverse is rational on a dense open. At (A,T,c)=(3,5,-2275/5696) the quartic has degree four and nonzero exact discriminant (receipt). Thus the generic polynomial is squarefree and nonconstant, not a square over an algebraic closure of the five-modulus field. This proves geometric integrality of the generic graph fiber; the nonzero discriminant is a witness for a nonvanishing polynomial, not a zero extrapolation. The derivatives of c at the actual spectral residual calculation graph point are -139825/2281248 and 123235/760416, giving dy/dz=3995/10563, exactly the frame derivative used by spectral residual calculation.

Use a reference external point beta and a source external point beta' with m(beta)=m(beta'), and attach the receiver cubic variables u,a,b to beta'. At the actual spectral residual calculation point the graph-fiber partial and the cubic b partial are nonzero (exact anchor calculation). Consequently this relative source is smooth of dimension 9 (6 reference base + 1 graph fiber + 2 receiver surface). Its projection to the original six-dimensional source base and the receiver surface is dominant: locally it is smooth of relative dimension one at the diagonal graph point, by solving the graph equation in beta while leaving beta',u,a,b free. Equivalently the generic graph fiber and then the generic receiving cubic are geometrically integral, so no additional horizontal component is selected by the smooth anchor. Restrict to the component containing this anchor and the indicated unit opens. The exact five-modulus frame compensation maps the total to that of beta while preserving the rank-four receiver. This is a relative construction over the full external base.

exact anchor calculation's exact vertical minor at this anchor establishes three independent fixed-total directions. The absolute rank is nine because the base projection is the identity. The 172-pivot relative local ring R is regular of dimension ten, and the augmented rank 173 makes the receiver rank normal h a regular relative parameter. The relative source lies in h=0; its image is dense in the regular nine-dimensional divisor D=V(h). Thus g_i in (h) for all 84 omissions, with e_i=g_i/h regular in R. This proves the missing local divisor hypothesis directly from the actual source; no identification of unrelated off-shell pivot presentations is needed.

## 4. All-orders closure and transverse generic arc

Use the spectral residual calculation sections 1–4. The three donor word determinants are exact zero over the six-variable characteristic-zero field, verified by injective exponent packing and coefficient-height bounds. The EE and other five target checks, plus reflection/moving identities, give the nine target conditions. The relative Grassmannian lemma gives exact spectral residual membership in each selected pivot system. The normal and moving-frame audits give e(q)=0 and the actual divided residual coefficient maps. Substitution yields Qe=0 in R; an 84-square minor of Q is a unit by the four independent nonzero residues 1785,5839,45409,13532 at primes 3943,18307,65521,65519. Invert it: e=0 and J=(g)=0 in R. This uses modular arithmetic only for nonzero minors, not for generic zeros.

Localizing at the prime (h) gives a regular one-dimensional local domain whose residue field is the function field of D. The corresponding completed ring, after choosing a coefficient field over the reference base field (equal characteristic zero and separable residue extension), is isomorphic to k(D)[[h]]. Alternatively the relative smoothness and the nonzero vertical normal give the same formal arc by the implicit function theorem. With h mapped to t this yields a compatible arc over the generic divisor and with the reference total fixed. Its receiver rank increases because h is the rank normal; the rank-four minor remains a unit. The relative source dominance just established allows this arc to be pulled back after field extension to the generic actual regular aggregate construction/root-free receiving chart source point. The source branch is not asserted to specialize along a singular generic coordinate at p.

## 5. Ordered ambient transfer using the corrected marked family

We do not use the old 150-column rank receipt as though all its columns were the integrated family tangent. Use the integrated divisor calculation correction: the five compact external coordinates project identically and the three actual internal directions (receiver0, receiver1, graph_v) have determinant 1/4 in the other free grade-divisor coordinates. Thus the integrated compact marked source has rank eight. Use the 142 genuine smooth directions (141 symmetries plus the independent sixth-line transport) of the recorded ambient equivalence, with transport and rank-divisor calculation's correction. The sixth-line ODE identity was replayed on all 512 target entries and transports every compatible core decomposition, not merely the old one-dimensional arcs. The original compact/full ideal equivalence verifier also freshly passed the universal free-word identities and marked units. All 32 exterior terms and the full-rank mode embeddings are from the same auxiliary ambient source. These are the regular aggregate construction/regular pivot construction/ordered tangent calculation/right gauge calculation/integrated divisor calculation ordered spectral transport and corrected integrated-family lemmas; not an additional assumption that ordered tangent calculation's recorded tangent hyperplane equals the integrated hyperplane.

For clarity, one may work with the resulting 150-parameter **formal** source at p, rather than requiring an algebraic parametrization of the ODE. Let its power-series ring be S0 and field F0=Frac(S0). The formal map from the ambient local ring to S0 is surjective on cotangent spaces (rank 8+142), hence its completion map is surjective. The prime kernel on the uncompleted ambient affine coordinate ring defines an irreducible B through p of dimension at least 150: the completed local ring of its quotient surjects onto S0. The map on the regular eight-parameter core source injects its local domain into the power-series ring, hence F0 contains its generic function field. Choose a common extension L of F0 and the dominant relative divisor/source fields so that their generic ordered core data agree. Existence follows from the dominance just proved and finite spectral extensions. Thus we need neither a global algebraic sixth-line parametrization nor an assertion that its formal image has dimension exactly 150.

The grade-preserving graph of G0 gives receiver first-mode rank <=4 everywhere on B (integrated divisor calculation/transport and rank-divisor calculation, original ordered group [14,37,43,47,8,24,27,34], mode 1 in the original zero-based convention). Common embeddings, sixth-line common transport, orbit motions and term scalings preserve that rank. The reference matrices and simple normalized generators are units over the generic field and lift on the new arc. For each aggregate Hensel-lift the eight distinct eigenvalues and their rank-one spectral projectors. Each commuting normalized slice acts by a scalar on each rank-one projector. Multiply projectors by the reference and factor using a unit entry; choose the ordering and the two term rescalings to agree exactly with the original ordered factors at t=0. This is possible over L[[t]], not just up to an unordered decomposition. The paired left/right factor bases are invertible, so their eight rank-one products are linearly independent (transform both bases to standard ones). Therefore the aggregate first-mode flattening rank equals the rank of the eight actual first-mode factor columns. Invertible common mode gauges and the original full-rank embeddings preserve the rank test. Undo the fixed root-free receiving chart-to-regular aggregate construction and ambient gauge at the generic source, with the other 32 terms held fixed on the transverse arc. The exact fixed-total identity guarantees all Brent equations on the resulting formal ordered 48-term tuple. Its reduction is the generic point of B and some actual receiver 5-minor is nonzero on the arc.

Let A_br be the ambient affine Brent coordinate ring and p_B the prime of B. The arc induces A_br -> L[[t]], with prime kernel q_arc contained in p_B. That receiver 5-minor is in p_B but not q_arc, giving strict containment. Hence V(q_arc) contains B strictly, passes through p, and has dimension at least dim B+1 >=151. As p is a closed point of a finite-type irreducible variety over Q, its local dimension in V(q_arc) equals that dimension. Finally the original ordered Jacobian 2153 minor (2 mod 3, Jacobian calculation independent replay) yields embedding dimension <=2304-2153=151. Krull dimension is no greater than embedding dimension. It follows that both are 151 and the local scheme is regular, hence smooth over the perfect field Q.

This prime-chain argument needs no equality of the new generic pivot ideal with the old marked pivot ideal off shell. It also avoids any extrapolation from finite-order jets or sampled zero determinants.
