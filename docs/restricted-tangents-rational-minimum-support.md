# RESTRICTED_TANGENTS: item 9 marked rational minimum-support candidate

The original manuscript's known space is O + K_C + <D'(t)>. RationalMinimum
defines these three subspaces explicitly, proves the lower bound for every
representative outside their sum, and exhibits the source-bound affine
tangent with support exactly sixteen at both t=1/4 and t=2.

The only new numerical checks after the existing modular quartet rank
certificates are 32 entries in two four-by-four matrices. Independent exact
rational replay from the original chart numerators and transport tables
found determinants 1/131072 and 1/2048. The Lean statements re-evaluate
each entry; the recorded numerical values are not axioms. The local
rescaling sum is reduced from 96 directions to the two directions of the
term containing the pivot.

No Lean compilation or CI dispatch was performed. The source is a proof
candidate pending kernel acceptance. The manuscript's additional statement
of the minimum over F3 and on a rational Zariski-open set is not yet
discharged by this marked rational theorem.
