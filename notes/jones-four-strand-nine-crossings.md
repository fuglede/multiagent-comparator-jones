# The four-strand nine-crossing case

If any generator occurs once, the existing interval cut reductions
give detection. Otherwise a four-strand knot of length at most nine
is in the seven-crossing range or has exactly nine crossings.

For the nine-crossing case, cycle to the middle generator. The two
outer generators commute, so each intervening block can be ordered
with the first generator before the third. The order proof carries
an Artin equivalence and a permutation of signed crossings. A bounded
unsigned check covers these words by 102 cyclic representatives.
For each one, the sign list uses one sign per consecutive run of
equal indices. Opposite signs within a run give a cancellation that
takes the word into the seven-crossing theorem. Mirroring allows the
first sign to be positive.
[Block ordering](../Proofs/FourStrandBlockOrder.lean) ·
[Cyclic cover](../Proofs/FourStrandNineCover.lean)

At bracket parameter two the Burau parameter is (1/16). Scale each
Burau generator by 16 and use integer column updates for the two
trace blocks. For length (m), let (T_3,T_2) be these scaled traces.
Set (D=(-64)^{p}(-4)^{n}), where (p) and (n) count the positive
and negative crossings. Lean derives the necessary equation
[
  69905cdot16^m+4368T_3+256T_2=-1088D
]
from the four-strand Jones trace formula. The weighted trace
normalization supplies the constants and the sign.
[Integer trace](../Proofs/FourStrandIntegerTrace.lean)

The certificate table assigns one replay to each of the 1,903
signings that pass the integer test. It shares 113 recipes across
these signings. The exploratory search used signed adjacent
projections to avoid repeated commutation classes. Eight of the
signings required a cancelling-pair insertion in the bounded
search. The kernel checks the table against the full enumeration
and replays each prescribed sequence without running the search.
Each sequence reaches a word with a singleton or length at most
seven. [Four-strand detection](../Proofs/FourStrandNineCrossings.lean)

For arbitrary braid width, a word of length at most nine falls
under the three-strand result, this four-strand result, or the
established detection theorem at crossing excess at most five.
Combined with the seven-strand Markov certificate, a possible
counterexample at excess at most six must have an exact six-excess
representative on five or six strands with every generator repeated.
[Global length bound and width reduction](../Proofs/NineCrossingDetection.lean)
