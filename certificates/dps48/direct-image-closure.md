# Direct boundary and image-closure transfer

This replaces the marked eight-dimensional pivot-hull premise of the
earlier dimension argument. The remaining mathematical inputs are the
previously documented generic receiving compatibility, the nine-target
spectral identities and the actual relative-ring closure. No isomorphism
of an eight-dimensional marked ring and a ten-dimensional relative ring
is required.

## Direct boundary

Write H for the gauged original first four slices, E=Y T1, M=H-E,
and R for the reflected receiving vertex. In the two parity grades the
exact vertex identity is

    Vframe R = E + diag(Ve,Vo) M,
    Vframe = diag(Ve J,Vo J), J=[[0,-A],[1,0]].

At ruling parameter u=0 choose Ae=J^(-1)(Ve^(-1)-I).
The generic boundary identities B01=A B10 and B00-B11=cg B10 imply
tr Ae=0 and cg Ae00+Ae01+A Ae10=0. The latter kills the four-slot
correction. Thus Ve J Ae=I-Ve. With the established odd boundary
matrix Nv and scalar lv, the displacement has delta_N=I-Nv and
q=1/lv. Its odd mixing satisfies

    Vo J Ao = adj(I-Nv)/lv - (q-1) Vo = q(I-Vo).

Both identities are universal rational identities. It follows that
the actual root-free receiver Hrecv satisfies Vframe Hrecv=H.
The homogeneous even-pencil block determinants of H agree: five
pencil-parameter evaluations are exact polynomial identities over
Q[A,T,s,r], and the pencil degree is at most four. This places the
chosen point on the receiving cubic at u=0. The primitive cubic
over the DVR at u=0 has integral generic fiber and nonzero specialized
equation, so this point is in the closure of the generic cubic.

Undoing the physical gauge gives the original common-gauged aggregates

    (H,Y^(-1) H), (0,T1-Y^(-1) H).

The exact marked graph calculation gives L=vY regular with det L=1
at v=0. Hence Y^(-1)=v L^(-1) extends and vanishes there. After
undoing the common mode gauges, the image closure contains the
original marked pair (T0,0),(0,T1). There is no need to evaluate a
singular generic reflected frame at the mark.

## Rank and strict inclusion

The absolute compatible source has dimension eight. At the actual
rank-84 anchor (A,T,t,r,v,k)=(3,5,2,3,2,-1), u=1, the five-modulus
Jacobian minor is 10152765/32444416, or 1664 mod 3943. The three
vertical columns at fixed reference base have minor 2206 mod 3943
on receiver rows (0,256,257). Common-total frame uniqueness follows
from the row-rank-eight original total; undoing the reference frame
is a constant invertible output change on the vertical columns.
The five base directions lift through the smooth relative source,
and the resulting block-triangular rank-eight minor is 3794 mod 3943.
Therefore the compatible absolute image closure B has dimension
eight, and the direct boundary argument places the mark in B.

Use the relative pivot closure at the actual u=1 anchor: its
ten-dimensional regular ring has the regular receiver-rank divisor
h=0, and the compatible source has rank nine into that divisor.
The 84 omissions vanish by the divided spectral membership and unit
minor argument. The irreducible image closure C of this component,
after undoing the reference gauge, contains B by dominance of its
divisor. All receiver five-minors vanish on B, while a Schur
five-minor is nonzero on C. Thus B is properly contained in C and
dim C is at least nine. Marked ordered spectral recovery is etale,
and the established unrestricted ambient reduction adjoins 142
free formal coordinates. This gives the dimension-151 conclusion
from the stated certificate lemmas, with the tangent upper bound
151.

## Exact replay and scope

The new direct-boundary verifier regenerated all 1024 actual-anchor
aggregate entries and the three vertical derivatives; checked 256
boundary entries over the full fixed-modulus graph field; checked
the universal zero-section identities and the full-base even-pencil
determinant equality; and replayed 256 original-target entries,
32 graph-shift entries, 224 structural zeros, and all eight
regular marked L entries. The fixed-modulus regression is not used
to extrapolate a full-base zero.

The separately supplied DPS48_direct_boundary_closure.zip has SHA-256

    abdcab1a137240977aecd7eef9670138c1e4b490a4831164157aef80579c3834

It contains the proof, rational witness, source inputs, verifiers,
logs, and an input manifest. The archive is not embedded in this
checkout. This note closes the direct image-transfer implication
using the specified earlier certificate lemmas. It does not claim
an independent end-to-end replay of the full historical nonlinear
compatibility and relative spectral proof chain. The manuscript's
unconditional equality statement is not promoted by this note alone.
