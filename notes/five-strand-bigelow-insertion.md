# A five-strand Burau kernel insertion detected by Jones

The inserted word is the commutator of the two conjugated twists in
[Bigelow's five-strand nonfaithfulness proof](https://msp.org/gt/1999/3-1/gt-v3-n1-p16-p.pdf#page=7).
The Lean definition uses the displayed factors and makes no assumption
about the length of a simplified representative.

Lean checks that the commutator fixes each reduced Burau basis vector
at every nonzero rational parameter. The computation uses four sparse
Laurent polynomial columns and a specialization theorem for each
generator. Appending the commutator to the four positive stabilizations
of the one-strand unknot therefore preserves the Burau matrix and the
writhe. The appended word still has a one-component closure.

At bracket parameter two, the scaled Jones evaluation of the appended
word has residue 2 modulo 11. The corresponding unit target has residue
5. The verified matching transfer checks the modular computation in
nine chunks, each containing fourteen crossings. The mismatch proves that
the appended word's Jones coefficients are nonunit. The standard
five-strand unknot has coefficient function one. The five-dimensional
Temperley–Lieb traces of the two words differ at the same parameter.

The example exhibits a five-strand Burau kernel insertion that changes
Jones. The unrestricted detection and four-strand faithfulness questions
remain open.

Checked `MatchingJonesEvaluation` and `FiveStrandBigelowInsertion` with
Lean 4.36.0 and independent kernel replay. The axiom audit allows only
standard Lean axioms.
