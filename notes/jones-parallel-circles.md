# Infinite unknot lines and a purely polynomial counterexample criterion

Suppose \(K\) has disjoint twisting disks with boundary circles
\(C_1,\ldots,C_n\) and algebraic intersection zero with \(K\)
at each disk. In particular these may be the antiparallel
crossing sites in the [binary formula](jones-seifert-flow.md).
Use a common surgery convention, meridian plus the number
of full twists times the zero longitude. We need the following
stronger form of the [unknot locus theorem](jones-unknot-loci.md)
for this situation.

**Theorem (paper).** Twist at rates \(a_i\in\mathbb Z\)
along a parameter \(s\in\mathbb Z\). Discard zero rates.
If infinitely many of the knots are unknots and a site
remains then at least one of the following holds in the
original link of \(K\) and the **active** circles.

1. An active circle is split from the rest.
2. Two active circles cobound an embedded annulus disjoint
   from the remaining link.

Delete a split circle, or replace a parallel pair by one of
them at the sum of their rates. Delete a resulting zero rate.
These operations preserve the family up to knot type at every
parameter. Thus infinitely many unknots occur if and only if
the base knot is trivial and the process can remove all sites.
In that case every parameter gives the unknot, and **any**
choice of the available reductions works.

Here is a consequence not requiring any recognition of the
base knot, a tangle or a 3-manifold.

**Counterexample criterion.** Suppose a nonconstant affine
line of *signed totals* on the distinct nonzero crossing
labels has Jones polynomial one everywhere. If **every**
label moves, then all but finitely many knots on the line
are nontrivial. Thus exhibiting even one such polynomial
identity, for data from an actual diagram, would refute
Jones detection. More generally the same holds whenever the
multivariable support after fixing inactive sites still
separates the active sites from each other and from zero.

This is conditional. No such line is known here.
The [odd-rate obstruction](jones-odd-rates.md) excludes
any such line for which the labels of odd rate already
span, and gives a determinant test for the remaining lines.
For spanning lines [the next coefficients](jones-three-odd-components.md)
force the odd rates to miss at least three dimensions.
The [reliability proof](jones-reliability.md) excludes spanning
lines on all closed braid diagrams and on all diagrams of
Seifert genus at most two.

## Proof of the topological theorem

The first operation is valid since twisting an isolated unknot
in a ball has no effect outside. For the second, the annulus
gives parallel copies in a solid torus, with framing zero
because their linking number is zero. In product coordinates
on the twice-punctured disk times a circle, filling the two
holes by meridian-plus-longitude twists gives a solid torus
with the two twist counts added on the outside. This also
follows from [the section calculation (3)](jones-unknot-loci.md#passing-a-slope-across-a-seifert-piece).
Simultaneously reversing a meridian and longitude does not
change a twist count. The other circles and the knot lie
outside this neighborhood.

If the original link is split, a sphere cuts off a nonempty
part of the unlink of active circles, away from \(K\).
That part is an unlink in its ball. One can intersect its
disjoint spanning disks with the sphere and remove circles
of intersection by innermost disk surgery on the sphere.
Thus an individual circle is split. Assume henceforth that
the link exterior is irreducible.

Use the same JSJ tree and retain the same boundaries as in
[the general argument](jones-unknot-loci.md#topological-reduction),
with the knot torus always retained. The slopes at the
active circles are \(\mu_i+s a_i\lambda_i\). Outside a
finite set of integers every hyperbolic piece remains
hyperbolic. On a Seifert piece each active filling has
distance tending to infinity from the regular fiber unless
the fiber slope is the longitude, in which case the distance
is always one. In particular no fiber-slope filling need be
considered outside a finite set.

If all pieces had incompressible retained boundaries after
these fillings, the filled knot exterior would contain an
injected peripheral \(\mathbb Z^2\), impossible for a solid
torus. By the Seifert boundary argument in the general proof,
there must therefore be a Seifert piece with **one** retained
boundary \(T\), for which the number of preexisting exceptional
fibers plus the number of active tori with nonlongitudinal
fiber is at most one. At least one active torus is present
there. Otherwise this was already a solid torus, impossible
at a JSJ torus, or the whole exterior with no active sites.

A piece with one active torus and no exceptional fiber is
\(T^2\times I\). Its retained torus cannot be an essential
JSJ torus. If it is the entire exterior, the link has two
components of linking number zero. The preferred longitude
of either component is zero in the homology of the exterior,
contradicting injectivity on homology for a product.

Hence at least one active torus has longitudinal fiber.
Since the link is algebraically split, every preferred
longitude is zero in the homology of the exterior, and its
meridians freely generate that homology (by linking numbers).
Regular fibers on the piece are homologous up to sign, so
**every** active torus there has longitudinal fiber. Two such
tori give the required annulus by lifting an arc in the base
that misses the exceptional points and extending the longitudes
to the original circle cores.

It remains to exclude precisely one active torus and one
preexisting exceptional fiber of order \(p>1\). Write \(C\)
for that active circle. Refill it at the **original meridian**,
of fiber distance one. The piece becomes a solid torus \(V\)
with core multiplicity \(p\) for the fibration, and \(C\) is
a regular fiber of winding number \(p\) in \(V\). For example
the meridian of \(V\) has intersection \(p\) with a regular
fiber by the product presentation. Any curve on \(T=\partial V\)
pushed just outside \(V\) therefore has linking number with
\(C\) divisible by \(p\).

On the other hand let \(b_0,b_1,b_e\) be the section boundaries
on \(T\), the active torus and the exceptional filling torus
before inserting the exceptional fiber. In the original link
exterior
\[
             b_0+b_1+b_e=0,\qquad p b_e+q f=0,
\]
where the fiber \(f\) is zero in homology. Taking linking
numbers with \(C\) gives \(\operatorname{lk}(b_e,C)=0\)
and \(\operatorname{lk}(b_1,C)=\pm1\), since \(b_1\) crosses
the longitude once. Thus \(\operatorname{lk}(b_0,C)=\mp1\),
a contradiction. This proves the theorem.

## Testing the hypothesis using only Jones coefficients

Use \(X=-t\). For the family at the active circles write a
multilinear expansion in independent factors \(z_i=X^{2 k_i}\),
with original crossing weights already in the coefficients:
\[
       P(z)=\sum_S P_S(X)\prod_{i\in S} z_i .
\]
For crossings use \(P=D^g V\); other two-strand sites admit
the same two-channel expression after clearing denominators.
Choose the same twist convention throughout, inverting all
twist parameters if needed. Independent twist values determine
the formal polynomial, by interpolation at \(k_i=0,1\)
in each slot over the field of rational functions in \(X\).

Form a column for each site, with a bit recording membership
in each \(S\) with \(P_S\ne0\). A split circle gives the zero
column, since all its twists are invisible, even after the
other independent fillings. Parallel circles give identical
columns, since for arbitrary other parameters the function
depends on them only through \(k_i+k_j\). Indeed substitute
\((z_i,z_j)=(z_i z_j,1)\) and use interpolation. Thus distinct
nonzero columns preclude infinitely many unknots.

For the crossing formula the original support contains precisely
the bridgeless sets. Each binary cycle gives one such set, and
different nonzero labels can be separated by a binary cycle.
If all labels move, the columns are therefore distinct and
nonzero. This proves the criterion stated above.

**It is enough that the moving labels span \(H^*\).** To see
this even in the presence of fixed labels, specialize \(X=1\)
in the coefficients, keeping \(z_i\) formal. In the Seifert
state formula all fixed labels are included and \(D=0\).
The summand prior to the products is now 1 exactly when
the omitted moving labels span \(H^*\), and zero otherwise.
Equivalently contract the forest of fixed edges, taking
one representative edge for each moving label and contracting
the remaining copies too. These contracted edges form a forest
since no nonzero cycle vanishes on all representatives. The
binary cycle space of the contracted graph is the old cycle
space projected to those representatives, since forest
contraction preserves cycle rank and this projection is
injective. The specialized coefficient of a set \(S\) is
therefore the alternating forest sum on \(S\) in the contracted
graph. By the [support proof](jones-seifert-flow.md#exact-support)
it is nonzero for every bridgeless set, including loops.
Once again the cycles distinguish all the columns.

In particular for a genus \(g>0\) diagram, an infinite
unknot line can never move a spanning set of the \(2g\)
binary dimensions in the totals. A counterexample candidate
from a spanning line must move **more than** \(2g\) distinct
labels by the [principal determinant test](jones-crossing-rank.md#lines-inertia-and-dimension).
For this last application choose one site for each label.
A binary basis corresponds to the complement of a spanning
tree in the Seifert graph. Alternatively at \(X=1\) in
the coefficient calculation above, with just the basis
moving the contracted graph is a bouquet of \(2g\) loops.
The coefficient of the product of all \(z_i\) is then
\((-1)^{2g}=1\). To see directly that this rules out a
Jones-one line on that basis, use the mixed difference at
the point \(k_i=0,1\) of the signed evaluation \(V(-1)\).
Before specialization the difference is
\(P_{\rm all}(X)(X^2-1)^{2g}/D^g\);
the limit is \((-4)^g\ne0\).
The evaluation is multi-affine in the \(k_i\), since the
loop parameter is zero there and each added twist acts by
a unipotent shear. Its degree-\(2g\) coefficient along the
line is consequently nonzero.

## Further polynomial reductions

If some columns coincide or vanish one can continue without
any topological choices. Drop a zero column by setting \(z_i=1\).
Merge equal columns by retaining one variable, setting the
other to 1, and adding their rates. A zero rate is immediately
fixed to \(z_i=1\). Recompute the support after specialization.
If this process stops with **any** variables remaining, then
only finitely many knots on the line are unknots.

To justify the last claim, the polynomial procedure has a
unique terminal result up to names. Two disjoint available
reductions commute after substitution, since a column equality
or vanishing persists when other variables are set to one.
Overlapping reductions at zero columns can just remove them
all. For three equal columns the polynomial sees only their
product; either first pair leads to a single variable with the
total rate, or none if the sum is zero. This also covers a
pair summing to zero at the intermediate stage. Thus two
immediate choices always have a common subsequent result,
and induction on the number of variables proves uniqueness.
Every topological reduction is a valid polynomial reduction.
The converse is not required and is not asserted.

**A restriction on maximal Jones-one spaces.** Take any affine
family of antiparallel crossings with a Jones-one identity,
and use any integral base point. If every knot is trivial,
choose a generic integer direction in the family, meaning
that exactly those subset sums of rates vanish which vanish
identically on the direction space. The finite set of other
hyperplanes can be avoided. Topological reductions on the
line then work for the whole family, since each surviving
rate is a sum on a disjoint group of original sites. The only
equations imposed on changes from the base are that the sums
over certain disjoint groups be zero, counting initially fixed
sites as singleton groups. Sites removed as split contribute
no conditions. Every change satisfying these equations still
reduces to the same base unknot.

Consequently, if a **maximal** rational affine Jones-one
space with integer points has direction space not defined by
zero sums on disjoint subsets, it contains a counterexample.
In fact the [unknot locus](jones-unknot-loci.md) inside it
is then contained in a finite union of proper affine spaces.
The argument with a generic direction also shows directly
that maximal unknot spaces for these sites have this simple
form. This does not address isolated points.
At the [dimension bound](jones-maximal-dimension.md), the
Jones polynomial itself forces the zero sums on disjoint
subsets, and the geometric reductions always succeed.

## Fixed examples

~~~sh
python3 -S scripts/jones-circle-line.py --self-test
python3 -S scripts/jones-circle-line.py 2 1 1 -1 --rates 1 0 0
python3 -S scripts/jones-circle-line.py 3 1 -2 1 -2 --rates 1 1
~~~

The [checker](../scripts/jones-circle-line.py) uses the base
diagram's labels in increasing bit-mask order. Omitting the
rates prints this order and the original signed totals.
Optional base totals of the same parities allow starting
elsewhere in the twist family. The variable at each label
adds twice its rate times the integer line parameter to the
signed total. The checker uses subset inversion for the
independent coefficients and groups by rate to check the
entire line without sampling. It does not construct an
unknot isotopy when polynomial reductions succeed.

In the first braid example the fixed opposite singleton
crossings cancel by the rank-two argument, giving actual
unknots for all parameters. The polynomial test correctly
removes the one invisible variable. The second braid has
two independent moving labels. Its Jones polynomial is
not identically one along the line and the two columns
remain distinct and nonzero.
