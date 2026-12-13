# A loopless graph on the piercings of any ribbon disk

There is a way to avoid the self-loops in the
[star presentation](jones-ribbon-cycles.md). It works directly on
an immersed ribbon disk. No band slides are needed. It gives
a test on all ribbon presentations, including those of a knot
summed with its mirror. The price is a second kind of two-cycle.

## Two preimages of each singularity

On the abstract disk \(D\) a ribbon singularity \(i\) has one
proper arc \(p_i\) joining the two boundary points and one
interior arc \(a_i\). All these preimage arcs are disjoint.
Let \(F_i\) be the side cut off by \(p_i\) **opposite** \(a_i\).
Use the open side relative to \(D\), so the chord itself is
omitted. Make a directed graph on the singularities by
\[
                        i\to j\quad\text{if } a_j\subset F_i.
\]
There are no loops. This graph is independent of knotting of
the bands. All conclusions here are paper proofs.

Use one [triple box](jones-ribbon-cycles.md#local-coordinates-and-multiplicities)
per singularity, pulling \(a_i\) toward a free boundary interval
of its own component of \(D\setminus\bigcup_j p_j\). Such an interval
exists because cutting along disjoint proper arcs leaves disks
with boundary intervals on the original circle. Disjoint paths
to these intervals exist by successive cuts from interior disks
to the boundary. All other singularities can be avoided. The
target rim point has the same side as \(a_i\) relative to every
cut. The two sides of the strip crossing at \(p_i\) give the
other two strands. Removing a full twist in this box clears
just that piercing, allowing the compensating strip framing
as in the star construction.

One may also start with **grouped boxes**. Use one cut through
the band at each box of nonzero power \(k_i\), and a single
target in the component of its rim arc. The box winds the strip
\(|k_i|\) times there, with no intervening boxes. The preimage
data in this case refer to the diagram with one turn per box.
Set \(g=\gcd_i |k_i|\) for a nonempty collection.

## Acyclicity and shortest cycles

**Theorem.** An acyclic graph gives the unknot. If the shortest
cycle has length \(s\), then
\[
                 \left(\frac{t^{3g}-1}{1+t+t^2}\right)^s
                                   \mid V_K(t)-1 .                \tag{1}
\]
To compute \([x^s](V_K(e^x)-1)\), retain only the shortest cycles
whose \(F_i\)'s are pairwise disjoint. On each such cycle the
cyclic order is the order of the boundary intervals in \(F_i\).
Read the band across \(p_i\) **into** \(F_i\). As in the
[star calculation](jones-ribbon-cycles.md#two-tests-for-a-fixed-order)
let \(m_i\) be \(k_i\) times the sign of the rim orientation
relative to that forward direction in the box. Then the coefficient
is
\[
                 \sum_{\gamma\ {\rm retained}}
                          W(\gamma)\prod_{i\in\gamma}(-m_i).        \tag{2}
\]
Here the color word can be read using arrows reversed relative
to the graph above. Indeed a rim in \(F_i\) belongs to box \(j\)
when \(i\to j\), so the band-to-rim arrow of the star convention
runs \(j\to i\). The [weight](jones-annular-cycles.md#the-parity-of-3)
is always \(6\bmod12\). Every shortest cycle of length at least
three is retained.

**Proof.** In any subset of boxes suppose \(i\) is a sink, with
no target of a selected box in \(F_i\). Cut the strip just on the
\(F_i\) side of its box. The subdisk on that side is embedded.
It can meet other sheets only where it is the piercing strip.
In particular its interior misses the rest of the knot boundary.
Shrink its boundary interval across the subdisk to a short cap.
This cap cancels the twist at \(i\) by isotopy, since it pairs
two of the three strands in the box. Undoing the shrink shows
that the choices at \(i\) give isotopic knots. This is valid with
any subchoice of the other selected boxes. The empty choice has
an embedded spanning disk.

Deleting sinks proves the acyclic assertion. In the expansion by
twist differences every nonempty selection with a sink vanishes,
by cancellation of alternating subchoices. A surviving selection
therefore contains a directed cycle. This proves (1) by the
[local denominator calculation](jones-annular-cycles.md#why-a-cycle-is-necessary).
Only simple shortest cycles can contribute at order \(s\).

Two sides from disjoint proper arcs are disjoint, nested, or
cover the disk. If \(F_i\subset F_j\) on a shortest cycle,
the successor of \(i\) cannot be \(j\), since \(a_j\) is
outside \(F_j\). Its target lies also in \(F_j\), giving
a chord from \(j\) and a shorter cycle. If \(F_i,F_j\)
cover the disk, each target lies on the other side, so there
is a two-cycle. Thus for \(s\ge3\) the sides are disjoint.
In the disjoint case we have exactly the boundary order used
in the star proof. A selected interval has the outgoing and
returning strand of its own box with one rim point of another
box between them. The identical commutator calculation gives
(2).

For a covering pair the cyclic word on the six selected strand
positions is \(iii\,jjj\), since the **opposite** sides are
disjoint and each contains its own rim. At \(t=1\) each inserted
projector has zero contraction on its three consecutive positions.
Indeed the two band strands have opposite orientation, and the
rim can have either sign. In
\((3I+\sigma_b\cdot\sigma_c+(\sigma_b+\sigma_c)\cdot\sigma_d)/6\)
the first two terms cancel by the three Pauli squares, and
the two rim contributions have opposite signs. The contraction
is zero even before taking the final trace. This proves the
omission rule in (2).

## What remains of a covering pair

For two boxes alone the disjoint case has quadratic coefficient
\(6m_1m_2\). In the covering case cut along both proper arcs.
One gets a middle disk and two end disks, each carrying the
target of its own adjacent box. Equivalently there are two bands
out of a common root, each piercing its own leaf. Their passages
through one another in projection and their individual knotting
are unrestricted.

This case has Alexander polynomial one by
[the band recurrence](jones-ribbon-cycles.md#a-matrix-with-one-row-per-band).
Its first possible Jones difference is **cubic**, and the exact
test involves the bracket of a spatial handcuff graph. See
[the handcuff construction](jones-handcuff.md). For a larger
graph a covering two-cycle need not by itself determine the
cubic coefficient, since other selections can contribute at
that order.
