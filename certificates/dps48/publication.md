# Consolidated publication package

The manuscript and compiled [PDF](../../paper.pdf) include Theorem 6.1
(the characteristic-zero dimension 151 at DPS48) and Corollary 6.2 (the
integral completion over Z_3 and the smooth 151-dimensional special fiber).
The manuscript is based on revision 04fa80bb4aa821133ff460d4aebe7815fa4d65b6;
this revision adds editorial reproducibility instructions, PDF metadata and
line breaks without changing the mathematical theorem statements or proof.

The standalone offline bundle consolidates the original thirteen
characteristic-zero source ZIPs, their arithmetic and upstream execution
receipts, the integral local-coordinate certificate, the final selective
audit and the complete editable manuscript and compiled PDF. It is delivered
separately from this Git checkout.

    ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992  Brent_47_48_publication_definitive.zip

The outer 240-entry DEFINITIVE_MANIFEST.sha256 has SHA-256

    939740547cd5f3196a871dffb8ef23a486eb414e1a18c55d1900abc7abedb6a7

The PDF was built using latexmk/pdfTeX and has 23 pages. The manuscript's
compilation and the integral Jacobian checker and independent binary and
integral rank checks were rerun. The integral chart JSON is byte-identical
to the original. The new package's integrity/receipt-check mode returned
exit code 0. The original expensive arithmetic chain and upstream receipt
are preserved; a second full fresh arithmetic replay is not claimed.

From the extracted bundle, run

    bash verify_definitive.sh --check
    bash build_manuscript.sh

To perform a fresh arithmetic/upstream replay and the integral and binary
checks, run

    bash verify_definitive.sh /path/to/new-replay 4

The package is the consolidated all-orders/integral supplement, not a
duplicate of every ordinary checkout-wide finite-jet and surface certificate.
Those other files remain in the Git checkout. The full chain is a
computer-assisted proof, not a proof-assistant formalization or an assertion
of external peer review.

## Editorial title update

The Git manuscript and PDF now use the title *Exact Local Dimensions of the Brent Varieties V(4,4,4 | 47) and V(4,4,4 | 48) at Binary Decompositions and the DPS48 Point*. The offline ZIP and its manifest identified above are preserved as the preceding publication snapshot, with the former title. The mathematical content and certificates are unchanged.
