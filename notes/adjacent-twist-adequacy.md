# Adequacy from adjacent identical crossings

Use the constant resolutions with every smoothing bit zero or
with every bit one. For each of these resolutions, the cap rows
come from one crossing sign. A word is homogeneous by generator
if all occurrences of each generator have the same sign.
In a homogeneous word, switching a vertical row introduces the
first cap at its gap. The sides of that gap belong to different
circles, so the switch merges two circles.

For a cap row with an identical neighboring cap, the two strands
are joined at the boundary shared by the cap rows. Replacing the
chosen cap with a vertical row removes one circle. To see the
count, switch back from the vertical row. The neighboring cap
puts both strands of that row on the same circle, which splits
under the switch back. Caps at other gaps may share its columns.
The same split holds if the cap repeats elsewhere and neither of
its columns meets a cap from another gap. The other caps need
not be disjoint from one another.

If each crossing is protected by either condition, both constant
states are adequate. A nonempty word with two adequate states has
nonzero Jones coefficients at distinct degrees. Thus unit Jones
coefficients exclude a nonempty word that satisfies the local
condition and has no singleton generator.

For the detection theorem, only occurrences of repeated generators
need satisfy the condition. At a singleton cut the two narrower
words are filtered from the cyclic word starting just after that
crossing. Deleting the singleton preserves all identical neighboring
pairs. Filtering a generator interval retains both crossings of any
such pair at a retained generator. Translating the interval does not
change which gaps are adjacent. A generator repeated in an interval
was also repeated in the original word. These facts transport the
condition and sign homogeneity to each factor.

A unit-Jones knot has two unit-Jones knot factors at the cut. By
induction on width, their lengths are their gap counts. Adding back
the singleton gives minimum word length for the original braid,
which implies the unknot by the existing Markov reduction.

As a small Lean check, the four-strand word
$\sigma_1^3\sigma_2^3\sigma_3^{-3}$ has knot closure and satisfies
the neighbor criterion. The two positive generators share a column.
The adequacy theorem excludes unit Jones without evaluating its
Jones state sum.
