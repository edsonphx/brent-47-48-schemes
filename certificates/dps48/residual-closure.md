# Relative residual closure for graded commuting pencils

> **Scope.** This is a mathematical construction with explicit computational hypotheses, not a standalone certificate of the dimension-151 theorem. The public checkout verifies the original tangent bound and the graph-chart identities. The separate numerical coefficient tables and checkers are necessary to verify the remaining hypotheses. A reported successful calculation is not a replacement for its inputs, proof, and verifier. See [verification scope](verification.md).

The following argument assumes the indicated compatible-source, commutation, and relative-pivot identities. The generic polynomial identities and local nonvanishing conditions must be checked against the actual coefficient tables, not merely at a sampled point.

## 1. Donor rank-three identity over the full field

Use the actual the graph table and the source table matrices and variables A,T,s,r,z,y (s=tr in the root-free receiving chart coordinates). The donor is M=H−EE. `bind_source.py` checks all 256 entries, including 128 structural zeros, and all sixteen common row/column factors in the polynomial matrices used below. The paired lower-block parity gauge is a common conjugation. Common right factors cancel in normalized matrices and common left factors act by simultaneous conjugation. Consequently it suffices to use `row_reduced_M.json`.

Choose reference M1 and put a=M0 M1^-1, b=M2 M1^-1, c=M3 M1^-1. By the required compatible receiving-family lemma short-word theorem these matrices commute over the full field. The first even block of a has a cyclic vector v=M1,+ e2 (index 2 is zero based). At (A,T,s,r,z,y)=(3,5,6,3,−6,−5/2), the cyclic matrix [v,av,a²v,a³v] has determinant 2007 modulo 3943, the reference determinant is 2843 and the odd-generator determinant is 3753. These are nonvanishing certificates over Q, not rank upper bounds obtained from samples. On the cyclic open, a commuting matrix whose value on v lies in span(v,av,a²v) lies in span(I,a,a²) on the whole block. Since b exchanges parity blocks invertibly and commutes with the even words, the same relation holds on both blocks. Thus it suffices to prove three determinants [v,av,a²v,b²v], [v,av,a²v,bcv], [v,av,a²v,c²v] vanish.

For h,j=(2,2),(2,3),(3,3), let A0=M1,+, B=M0,+, E=M1,−, C=Mh,+ and D=Mj,−, where +/- denote the first/second row grade blocks. The denominator-free bordered matrix, with column widths 1,1,1,1,4,4, is

```
[A0 e2  B e2     0       0    B   C]
[  0      0    -B e2     0    A0  0]
[  0      0      0     -D e2  0   E]
```

Block elimination over the fraction field gives the indicated four-column determinant times det(A0)det(E), up to sign. `bounds.py` constructs these matrices directly. `verify_shrunk.py` checks all 360 exact entry divisions by nonzero common row or column factors in `shrunk_*.json` (108,120,132 for the three cases). These factors cannot change whether the determinant is zero.

`schur_fast.py` uses polynomial adjugate-vector products for the two four-square diagonal blocks in each shrunk matrix, then multiplies by the top blocks. Cramer's rule gives four polynomial columns p,q,x,y, after harmless multiplication by nonzero determinants and removal of exact common factors (including (s+r), sr+1, T and y where applicable). The factor screening modulo a prime is only a speed optimization: every accepted division is exact over Z. `project.py` verifies p0=p1=0, p3 and q0 nonzero, and constructs two annihilating covectors

    (q1, -q0, 0, 0),
    (p3 q2-p2 q3, 0, -p3 q0, p2 q0).

They are independent (the first has nonzero second coordinate, the second has nonzero third coordinate). Their common kernel is span(p,q), so the 4×4 determinant vanishes iff the determinant of their applications to x,y vanishes. Removing further exact common factors from the covectors and resulting columns preserves this equivalence.

### Deterministic polynomial identity check

`pack2.py` applies a unimodular exponent transformation (the second exponent gains the first, the fifth gains the sixth), removes common monomials and computes a containing mixed-radix box for the exponents of the final determinant. If the coordinate widths are R_i, the mixed-radix exponent map is injective on this box, including a possible common shift. Let H be the sum over the two determinant terms of the products of entry coefficient L1 norms; every determinant coefficient has magnitude at most H. Choose base B=2^b>2H. An integer polynomial evaluated at B cannot vanish if its coefficients have magnitude at most H and some coefficient is nonzero: divide out the least power of B and reduce modulo B. This proof also allows negative coefficients. Thus the exact GMP integer evaluation is a complete identity test, not a probabilistic substitution.

| Product | Radices | Digit bits | H | Exact integer determinant |
|---|---|---:|---:|---|
| b² | 22,14,10,9,16,8 | 80 | 10969238777103963389952 | 0 |
| bc | 21,13,10,9,13,7 | 72 | 1207718984238174830592 | 0 |
| c² | 20,12,10,9,14,6 | 72 | 2253395673667879305216 | 0 |

See `pack2_receipt_*.json` and `pack2_*.log`. The support-box bounds are 33.84,19.19,15.57 MiB respectively. They are not measurements of total process memory. All six variables are independent in this polynomial proof. Restriction to the actual root-free receiving chart external parameterization and moving graph fiber is therefore valid. Cyclicity and the odd-generator unit establish rank exactly three of the six even words. reflected ruling construction reflection is a simultaneous transpose-conjugacy with invertible graded slice change, so the homogeneous even quadratic span has the same dimension there. Changing the invertible reference divides the homogeneous word span by a common invertible square in the commutative algebra.

## 2. All nine relative target groups

`ee_gate.py` independently checks the 16 graph weight numerator/denominator scale identities and the three bordered minors of the four-by-six homogeneous even quadratic matrix over Q(A,T,z,y). The nonzero pivot certifies rank three. The paired grades give commuting ratios and zero grade trace. The required generic reference calculation `symbolic_targets.py` verifies the H group and four alternate-mode groups over Q(A,T,s,r). Its exact basis changes remove the diagonal EE weights in each selected pair by invertible coefficient matrices. Thus all nine target groups have commuting normalized ratios, grade trace zero, and quadratic-word rank three over the required relative base. The five generic reference calculation checks and both new donor/EE proofs are polynomial or exact rational identities, not finite-field rank-upper-bound arguments.

## 3. Relative Grassmannian closure lemma

For any of the nine groups, let a be even, b,c odd under Gamma=diag(I4,−I4), with the preceding commuting and rank-three identities. Let X be odd and Z even, and consider the spectral equations

    f=([X,Z], [a,Z]+[X,c]+Z b X−X b Z).

The exact rational checks at the donor source q give the common normalized quadric

    a²+alpha1 a+alpha0 I+eta c²+xi bc+zeta b²=0,
    X²+eta Z²+xi Z+zeta I=0.

The first five target coefficient columns have rank three there and generically (rank-three total word map plus a nonzero three-minor). Their normalized solution space is a smooth relative affine plane. The combined target/transfer coefficient system has a five-row unit minor at q, so the coefficients can be recovered regularly from X,Z on the common-quadric locus. Set d=xi/(2eta), kappa=eta d²−zeta, chi=alpha1²/4−alpha0, epsilon²=−eta, U±=a+alpha1 I/2 ±epsilon(c+db). All required scalar units hold at q. U−U+=chi I+kappa b². On the sum of two eight-dimensional modules define

    S0=[[-b,U−/kappa],[-U+,b]],
    J0=[[0,Gamma],[-kappa Gamma,0]].

Direct block multiplication gives S0²=−chi/kappa, J0²=−kappa and [S0,J0]=0. Their traces and the trace of their product vanish (use parity and tr(a Gamma)=0). After adjoining the nonzero square roots by an etale extension, the four joint eigenspaces therefore have rank four each. The graph of T=X+epsilon(Z+dI) at q is invariant under both operators, and the traces on the graph of S0,J0,S0 J0 are zero, by the exact GMP graph checks. Its joint eigenspace intersections thus have dimension two each. The product of the four relative Grassmannians Gr(2,4) supplies a smooth relative 16-dimensional family through the graph. Together with the two quadric coefficients it has relative dimension 18.

On the graph open, invariance gives T Gamma T=−kappa Gamma and T U− T−kappa(Tb+bT)+kappa U+=0. Put W=kappa T^-1, X=(T+W)/2, Z=(T−W)/(2epsilon)−dI. Parity follows from W=−Gamma T Gamma, commutation from [T,W]=0, and the transfer quadric follows from TW=kappa I. For completeness, put S_hat=(T/kappa)U−−b and S_tilde=T^-1 U+−b. The Riccati identity implies S_hat²=−chi/kappa and S_tilde=−T^-1 S_hat T. Therefore for H(t)=b+tI,

    (U−−W H(t))(U+−T H(t))=(kappa t²+chi)I.

The reverse product is identical (both factors are units in the Laurent-series ring at infinity, by their unit leading matrices). The factors are P+alpha1 I/2 ±epsilon(Q−dtI), up to reversing signs, where P=a−XH(t), Q=c−ZH(t). Hence [P,Q]=0. Direct expansion gives [P,Q]=−([a,Z]+[X,c]+ZbX−XbZ)H(t), so f=0. This is the graph invariance/Riccati identity argument written in the full 64 transfer coordinates; no simple spectrum of X is needed.

Recovering the normalized quadric from the five-row solve and the graph from X,Z provides a local left inverse on the image, with the chosen etale branches of square roots. Thus the graph map has injective relative differential. The 46 selected equations in f have independent differentials in the 64 coordinates at q (unit minors in `audit9_receipt.json`). Their smooth relative pivot germ has dimension 18. The graph map into it has an invertible differential over the same base and dominates the regular marked germ, equivalently the induced map on completed etale local rings is an isomorphism. All other spectral equations consequently belong to the selected ideal in that relative local ring. Faithful flatness of the etale extension descends the membership. This proves relative membership, including when the graph coordinate of a moving reference is an extra smooth base coordinate.

## 4. Pullback and rank 84

Retain the relative pivot chart regular relative ten-dimensional physical-pair pivot hull R and its nine-dimensional compatible divisor, under its required source-image/component binding. Let h be a local parameter defining the divisor at the rational donor source q (the source index 2 of moving-reference construction), g the 84 original omitted residuals, e=g/h in R. By required source compatibility g belongs to (h). The normal velocity audit establishes e(q)=0 after normalizing D(h)=1. `verify_normal.py` constructs the exact pencil bases from the recorded actual matrices, reconstructs their coefficients, and independently differentiates the reference/generator and the original eight-row linear slice recovery equations using the stored rational solution. The 512 entries of the total derivative are zero, the 256 first four receiver entries agree with the stored normal, and the receiver rank-four quotient of the normal has rank four modulo 3943. Thus the vector is genuinely transverse. `verify_frame.py` checks all 256 entries of the derivative of the graph frame and verifies the difference between both moving receiver velocities (dy/dz=3995/10563 in the the graph table coordinate convention).

For moving donor references, choose lifts of the graph coordinate to R agreeing on the divisor, with normal derivatives 0 and 1 as in moving-reference construction. Their corresponding first four receiver slices are divisible by h, because they annihilate the moving receiver slice span on the divisor. Normalize after dividing these slices by h; the reference is a unit at q. For alternate modes the same moving kernel appears as a column kernel; extend the moving frame to a regular invertible basis and divide the four divisible columns by h. The regularized reference is a unit at q, and its normalized ratios agree with the original ones over Frac(R). In each group the resulting aggregate normalized ratios F_i,G_i commute by the graded pencil construction. The actual total is Y+he. Write R0 for the original receiver reference before division, U=R0(Y0+he0)^-1, V=I−U, B_i=F_i−G_i, X=B_1 B_2^-1, Z=B_3 B_2^-1. The common dilation conjugation from diag(F_i,G_i), with complement normalized by B_2, gives

    C=B_2(V F_2 U−U G_2 V),
    D=B_2(V F_2+U G_2)B_2^-1.

The commutators of the dilation vanish; their blocks give, with tilde denoting normalized actual total,

    [a~,c~]+[X,Z]C−X[b~,c~]+Z[b~,a~]=0,
    [a~,Z]+[X,c~]+[X,Z]D+Z b~ X−X b~ Z=0.

Since a_i~=a_i+h(e_i−a_i e0)(Y0+he0)^-1, these express f=h H e for ordinary/alternate groups with C a unit. For moving donor groups C=h Cbar with Cbar a unit; cancellation in the regular domain gives f=H e. The coefficient matrices are regular. At q their values are exactly the formulas in `rank_stack.py`/`audit9.py`, with the divided moving second row equal to −K D. This uses e(q)=0, and all inverted matrices are units by the exact anchor tests.

By section 3, f=L f_selected with regular coefficients. At q the coefficient matrix is J[:,I] J[selected,I]^-1, where J is the spectral derivative in X,Z at fixed base. Substituting the exact pullback formulas and canceling h where required gives regular equations Qe=0. Their point values are H−J[:,I]J[selected,I]^-1 H[selected,:]. Stack the nine matrices, using the same 84 residual columns and the same 84 selected rows of the 576×84 matrix. The fresh exact graph audit and rank replay produce signed minors:

| Prime | Minor |
|---:|---:|
| 3943 | 1785 |
| 18307 | 5839 |
| 65521 | 45409 |
| 65519 | 13532 |

One nonzero residue would suffice: these minors certify a unit of the regular characteristic-zero local ring at q. This is not a lifting inference from finite-field zero tests. Inverting the unit coefficient submatrix in Qe=0 gives e=0, hence g=0 and J=(g)=0. The required relative pivot chart/moving-reference construction component binding transfers the identity by localization to the generic compatible divisor of the actual relative source. The result is all-orders vanishing on the relative four-dimensional compatible hull (ten dimensions including external parameters), not just a special-fiber result.

## 5. Ordered Brent ambient implication

Use the root-free receiving chart positive prime-chain criterion. Its H1 input is the irreducible 150-dimensional ambient source closure B through the ordered marked DPS48 point from compatible receiving-family lemma, dominated by the actual compatible source together with the exterior/embedding/orbit parameters. On B the designated eight receiver terms have first-mode rank at most four. The required actual ordered-factor binding identifies the graded aggregate pair with those 16 core rank-one summands of the ambient 48 terms; the other 32 terms are held fixed during a transverse deformation. The relative source maps to this ordered family, not merely to an unrelated tensor decomposition. This is precisely the auxiliary premise that must remain explicit.

Over a field L containing the generic full source field and finite spectral extensions, the regular relative hull with J=0 has a formal arc with h=t, holding the external parameters fixed and centered at the generic compatible source. The reference and simple-generator units lift. Hensel lifting of the simple eigenvalues and their rank-one projectors reconstructs the eight rank-one terms of each commuting aggregate over L[[t]]: factor each rank-one projector times the reference using a unit entry and read the polynomial slice weights on the eigenline. The required labels and unit rescalings identify the reductions at t=0 with the ordered terms of B. The fixed ambient gauge sends the exact compatible core tensor and the 32 unchanged exterior terms to the original matrix multiplication tensor. The nonzero receiver rank normal proves a rank-five minor of the receiver first-mode flattening is nonzero on the arc; since the eight reconstructed terms have invertible paired factor bases, a rank-five minor of their actual first-mode columns is nonzero as well. Undoing invertible mode changes and unit rescalings does not affect this rank test.

Let A be the ambient affine Brent coordinate ring after the requisite geometric base extension. The arc gives A→L[[t]], with kernel q_arc prime. The reduction modulo t induces the generic point of B, with kernel p_B. Thus q_arc⊆p_B, and the rank-five minor proves strict inclusion. The irreducible closure V(q_arc) strictly contains B and therefore has dimension at least 151, and contains the marked DPS48 point. Together with the required exact tangent dimension 151 this proves

    dim_p V(4,4,4 | 48) = 151.

Dimension is unchanged by the field extensions at this rational marked point. Equality with the tangent dimension also implies regularity (smoothness in characteristic zero) of the local scheme, subject to the same required premises. No off-shell identification of the old and new pivot hulls is necessary for this positive transfer. A fixed rational arc alone would not prove the ambient result; the full relative identities proved above are essential.
