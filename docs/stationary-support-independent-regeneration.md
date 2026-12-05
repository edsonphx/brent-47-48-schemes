# Independent regeneration of stationary quartet covers and modular support witnesses

The manuscript's minimum-external-support theorem (paper.tex lines 264–305) is supported by the following new independent arithmetic replay, using the original Laurent coefficient array and historical source records. Reviewed revision d4c6119fb81ffc4dbfca891f19d194fec218ae5d.

At both 2 and 1/4, the full Jacobian was reconstructed, without importing a pivot or kernel witness, and reduced by exact tagged ternary bit-vector elimination. The tangent, orbit, scaling quotient and core tangent dimensions are respectively 151, 141, 55 and 36. The core modulo scaling has dimension four. The orbit plus core has dimension 145; adding the original curve derivative gives 146. The actual rational witness extends this to 147 modulo three at both marks.

For each of four eight-element external lines, all 70 quartets were tested. Exactly 40 have rank 51 on the scaling quotient, and these cover all 56 five-sets in that line. Thus 560 quartet tests, 320 rank-51 quartets and 448 covered five-sets were independently determined. The full regenerated quartet lists are in the receipt; these are not read from historical certificates. The lower bound uses the manuscript's pigeonhole argument with the fixed partition.

The restricted Jacobian on the core and the sixteen active external terms has rank 1467 and kernel dimension 69 at both marks. Reducing the fresh tagged kernel basis against the 146-dimensional known span produces exactly one new direction; its sparse coordinate list agrees literally with the original recorded witness (324 nonzero coordinates at 2, 322 at 1/4). Its external support is precisely the stated sixteen terms. The independent rational witness regeneration and full polynomial differential replay are separate receipts.

Run `node verification/regenerate_stationary_support.mjs CHECKOUT`. The arithmetic body was executed against the pinned original Git blobs; the checkout CLI wrapper itself was not separately executed. The geometric and full-field persistence arguments and Lean kernel acceptance are separate. No existing Lean file or archive was modified.
