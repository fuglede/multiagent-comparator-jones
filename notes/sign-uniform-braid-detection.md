# Detection for positive and negative braids

The directed saddle proof now records which of its two outcomes holds.
The two outgoing edges in the original successor graph are cut.
If their sources originally shared a circle, swapping successors
splits that circle. If they belonged to different circles, it joins
the circles. In the all-vertical state the successor preserves the
column, so the two sources of each saddle lie in different circles.

For a positive braid the all-zero corner is vertical. The reduced
quantum shift there is the crossing count and the free-circle count
is the gap count. The lower extreme coefficient is a sign in
quantum degree `length - gaps`. For a negative braid the all-one
corner is vertical and the upper extreme is a sign in degree
`gaps - length`. The normalized Jones polynomial being one
forces the corresponding degree to be zero.

If a generator were omitted, its gap would divide the columns into
two sets preserved by the strand permutation, contradicting a knot
closure. With exactly as many letters as gaps, each generator occurs
once. Cycle the rightmost generator to the end and destabilize.
The other generators still occur once, so induction gives a Markov
equivalence to the empty one-strand braid.
