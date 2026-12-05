# Jones detection with one crossing of the minority sign

For a positive word of length $L$ on $n+1$ strands, write
$H=2(n-L)$ for its highest exponent in the bracket variable $A$.
For a smoothing with $k$ caps, $s$ distinct cap gaps, and $C$
closed circles, Lean proves $C+2s\le n+1+k$. A cap at a new
gap merges two circles. Another cap can add at most one. For
states whose cap column pairs are disjoint, the bound is exact.

Only the all-vertical state contributes at $H$. Its coefficient
is $(-1)^{L+n}$. At $H-4$ the all-vertical state contributes
$n$ times this sign. Each nonempty selection of $k$ caps at one
gap contributes $(-1)^k$ times the same sign. The signed sum over
nonempty selections is $-1$ for each occupied gap. Thus the
coefficient at $H-4$ is the leading sign times the number of
unused gaps, and vanishes for a positive word with full support.

For a knot word with one negative crossing, first suppose its
generator also occurs positively. The switched word and the word
with the crossing deleted are positive and still use every gap.
Let $H$ be the switched word's highest exponent. The skein
relation at degree $H$ equates the negative of the original
coefficient at $H+4$ with the nonzero leading coefficient of the
deleted word at $H+2$. Both second coefficients vanish. Unit Jones
forces $H+4=0$, so $L=n+2$. The existing near-minimum detection
theorem applies.

When the negative crossing is alone at its gap, the singleton cut
yields two positive knot words. Unit Jones coefficients for the
original knot imply unit Jones coefficients for each factor. The
positive leading coefficient forces each factor length to equal its
gap count. The cut preserves the total number of crossings after
adding back the singleton, so the original word has minimum
length. Mirroring handles a single positive crossing.

The proof uses symbolic Lean lemmas throughout. It covers arbitrarily
many strands and crossings and requires no finite search.
