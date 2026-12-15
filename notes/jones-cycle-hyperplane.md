# Missing one dimension of the cycle space still suffices

**Theorem (paper).** Let \(P\) be a finite simple graph with
a nonzero integral linear rate form \(\ell_e\) at each edge.
Let \(C\) be its binary cycle space and let \(L\) be the
reduction modulo two of the lattice of possible rate vectors.
If
\[
                        \dim C-\dim(C\cap L)\le1,
\]
the [all-terminal reliability expression](jones-cycle-directions.md)
is nonzero. This allows either sign at every edge. One can
saturate the lattice first, since inclusion of Laurent
lattices induces an injection of their group rings.

**Consequence for knots.** A spanning affine family with
fixed Jones polynomial on a diagram of genus \(g>0\) has at
least **\(g+3\) independent equations among the moving totals**.
Indeed in the [notation of the dimension proof](jones-near-dimension.md),
reliability must vanish and
\[
      \dim C-\dim(C\cap L)=(p-2g)-(p-b-k)=b+k-2g.
\]
Thus \(b+k\ge2g+2\). Since \(k\le g\) we get \(b\ge g+2\),
with equality requiring \(k=g\). But at that rank the
[paired character argument](jones-maximal-parity.md) gives
\(b\ge h+3\ge g+3\).

## The induction statement

As in the [full cycle space proof](jones-cycle-directions.md#a-binary-formulation),
take the coordinate columns \(v_e\) of the code, spanning
the binary vector space \(V=C^*\). We need only the condition
that every nonzero linear functional on \(V\) takes value one
on **at least three** columns, counting repetitions.
Write \(M\) for the lattice of integral linear forms on the
parameters. For a list of columns with weights \(z_e\) put
\[
            I=\sum_{F\ \mathrm{independent}}\prod_{e\in F}z_e,
        \qquad G(t)=\frac{t}{1-t}.
\]
Ordinary columns have weights \(z_e=G(Y^{\ell_e})\). Reliability
is \(I\) times the nonzero product of the denominators.

We allow one distinguished nonzero vector \(w\in V\).
Write \(Q=V/\langle w\rangle\) and use bars for projection.
The hypothesis on the rate forms is the existence of a
linear map
\[
       \pi:M/2M\longrightarrow Q,\qquad
                       \pi(\ell_e\bmod 2)=\bar v_e .               \tag{1}
\]
For the theorem take \(w\) vanishing on the hyperplane of
cycles realized modulo two. Lift a basis of that hyperplane
to parameters realizing its rate patterns. Evaluation of a
form on those parameters modulo two gives (1) in the dual
basis. When all cycles are realized, use the
[full cycle space proof](jones-cycle-directions.md) directly.

In the induction we also allow **zero or at least two**
copies of \(w\) with constant weight \(-1/2\), exempt from
(1). The claim is that \(I\ne0\) under these hypotheses.
We will use the case with no distinguished vector and
\(\pi\) mapping to \(V\) itself. This follows from the
full cycle space proof, since independence of the columns
implies independence of the corresponding forms even modulo
two. If restricting to a smaller list, a map into a larger
space can always be followed by a linear retraction onto
the span of the remaining columns.

Take a counterexample with the fewest columns. The empty
list has value one. Zero columns
can be discarded. We can assume that **no distinct column
is a coloop among the distinct columns**, meaning none lies
outside the span of all the others. Indeed if one did,
its copies would number at least three and contribute the
factor \(1+\sum z_e\). This factor and its value at
\(Y^{-1}\) add to two minus the number of copies, including
constant copies. The remaining list still meets the weight
condition by extending linear functionals by zero on the
removed column. If \(w\) is outside the remaining span,
projection is injective there and the full cycle space
proof applies. Otherwise use minimality.

Quotienting by a column and removing it also preserves the
weight condition. Every functional on the quotient lifts
to one zero on that column. The same holds for a quotient
by several columns, and zero columns can always be discarded.

## Proportional forms and poles at one

Group the ordinary rate forms by rational proportionality.
For such a group choose a primitive generator \(a\in M\)
of its line and put \(t=Y^a\). Write \(\ell_e=n_e a\)
within the group, with \(n_e\) a nonzero signed integer.
We will call the group a line of forms. Extend \(a\) to
a lattice basis. Specialization to \(t=1\) sends all other
forms to their nonzero images in \(M/\mathbb Za\). At
\(t=\exp(s)\) a weight on this line has expansion
\[
                   G(t^n)=-\frac1{ns}-\frac12+O(s).
                                                                    \tag{2}
\]
These expansions are over the rational function field in
the other variables.

All columns of this line different from \(w\) have the same
nonzero projection \(b=\pi(a)\), and their multipliers \(n_e\)
are odd. If any such column occurs then all multipliers at
\(w\) on this line are even. There are at most three types,
namely the two lifts \(u,u+w\) of \(b\) and \(w\).
Let \(A,B,R\) be the sums of \(1/n_e\) for the three types
in that order, using zero for an absent type.

1. **One type on the line.** Its reciprocal sum must vanish.
   Otherwise the simple pole coefficient is the negative of
   that sum times the independence expression after quotienting
   by the type and erasing the line. This follows by requiring
   the pole-generating column in the independent set. For type
   \(u\ne w\) use the image of \(w\) as distinguished vector.
   The new map (1) lands in \(Q/\langle b\rangle\), so it
   descends through \(M/\mathbb Za\). For type \(w\) the
   quotient is \(Q\), with no constant copies left. Use
   \(\pi(a)\) as the new distinguished vector if nonzero
   and the full cycle space proof otherwise. Thus the pole
   coefficient would be nonzero by minimality.
2. **At least two types.** We must have
   \[
                              AB+AR+BR=0.                          \tag{3}
   \]
   Any two types span the same plane, and a triple is
   dependent. The double pole coefficient is the left side of (3) times
   the expression for the remaining list in the quotient
   by this plane. Here the descended map to \(Q/\langle b\rangle\)
   gives the full cycle space hypothesis and all constant
   copies disappear. This proves (3).
3. **At least two ordinary columns different from \(w\) on
   every line using any.** A single one with no other type
   is excluded by step 1. With \(w\) present, (3) forces
   \(R=0\). Thus there are at least two ordinary copies of
   \(w\) on that line, with total limiting weight minus half
   their count by (2). Take the simple pole of the lone
   other column, quotient by it and replace those copies of
   \(w\) by constant copies. This works because an independent
   set uses at most one copy of \(w\), so only their sum
   matters. We get a nonzero multiple of a smaller instance
   of the induction statement, again impossible.

Here and below saying a type has both signs on a line refers
to the signs of its multipliers. A vanishing reciprocal sum
on a nonempty type requires both signs.

## Limits in integer directions

For each \(b\ne0\) occurring in \(Q\), group together all
columns projecting to \(b\), on all lines. Such a group
can contain one or both lifts. An ordinary copy of \(w\)
is said to be attached to \(b\) if its line also has
columns projecting to \(b\). This assignment is unambiguous
by (1). Leave the other copies of \(w\) separate.

Choose a generic parameter direction, so all ordinary forms
are nonzero on it. Send the one parameter to positive
infinity. Retain the columns with positive rate, with weight
\(-1\), and discard those with negative rate, with limiting
weight zero. Constant copies of \(w\) count as half a copy
each. We will use the following two facts.

* By the [alternating sum proof](jones-cycle-directions.md#choosing-a-direction-at-infinity)
  the limit is nonzero if the retained list has no coloops,
  **counting copies**. For a fractional count at \(w\) use
  the floor, provided it is positive. Adding a further copy
  of an already retained column preserves rank and absence
  of coloops. The two integer limits have the same strict
  sign, and the expression is affine in the count.
* We may specify a sign on one line over each of any
  independent set of distinct \(b\)'s. The primitive
  generators are independent over the rationals by (1).
  Solve for prescribed values, perturb away from all
  hyperplanes and clear denominators.

Write \(p_b\) for the number of retained columns over \(b\),
and put
\[
 s_b=\#\{\text{retained copies of }w\text{ attached to }b\}
                 +[\,\text{both lifts of } b\text{ retained}\,].
\]
Let \(s_0\) count the remaining retained copies of \(w\),
including the floor of the total constant weight in absolute
value. If there are any such copies before taking the limit,
then \(s_0\ge1\) by step 1 and the convention on constants.

It suffices that the retained projected list on the nonzero
\(b\)'s has no coloops, counting copies, and that
\[
                            s_0+\sum_b s_b\ge2.                  \tag{4}
\]
Indeed a functional killing \(w\) cannot be one on just one
retained column by the projection test. A functional taking
one on \(w\) is one on at least the count in (4), since it
takes opposite values on two different lifts. Another
sufficient condition is simply to retain every distinct
original column, by the initial coloop reduction.

## Two uses of the pole at minus one

Consider a line over \(b\ne0\) with \(R\ne0\) and \(N\)
columns different from \(w\). At \(t=-\exp(s)\) the \(w\)
weights still have expansion (2) by evenness, while the
\(N\) other weights tend to \(-1/2\) by oddness. The simple
pole coefficient is \(-R\) times the independence expression
on \(Q\), with total weight \(-N/2\) for the indicated copies
of \(b\). Other copies of \(b\) keep their specialized weights.
Off the line, the forms on \(M/\mathbb Za\) can have a sign
in front of their monomials from setting \(t=-1\). This
does not affect the limit at infinity. We claim the pole
coefficient is nonzero in either of the following situations.

**First**, suppose \(b\) is a coloop among distinct nonzero
projections and this is the only line over \(b\). Then
\(N\ge3\), by lifting the functional supported on that group.
There is an independent factor \(1-N/2\ne0\). For all other
groups, each line has at least two columns different from
\(w\) by step 3. Use a direction in the remaining parameters
as follows. Among groups having no line with both signs on
their copies different from \(w\), select a basis for their
span and make one line in each selected group positive on
these copies. These groups, if retained at all, have at
least two retained copies. Every other group has at least
one. In any of these latter groups which is a coloop among
the distinct projections, arrange at least two. This needs
only one sign prescription. There are at least three copies,
so on a single line choose the majority sign. With several
lines one already guarantees a copy, and we can make a copy
on another line positive. The basis and extra coloops are
independent even modulo \(b\), so the prescriptions are
possible in the remaining parameters by (1).

The retained list now has no coloops. A single retained copy
belongs to a group outside the selected basis which was
not a coloop. Any missing projection is spanned by the
retained basis, so that single copy remains redundant. Thus
the limit of the remaining factor is nonzero. This rules
out the first situation.

**Second**, suppose for every other nonzero projection
\(b'\ne b\) there is only one lift and no attached copy of
\(w\). Each such group is retained in every generic direction
in the remaining parameters by step 1. No such \(b'\) can
be a coloop among distinct projections, since its unique
lift would have been a coloop among distinct original
columns. The count at \(b\) is at least \(N/2\ge1\).
If \(b\) is a coloop and \(N=2\), another copy over \(b\)
exists by the weight condition. Make one such copy positive
in the remaining parameters. The resulting list has no
coloops, again taking the floor at \(b\). The nonzero limit
rules out the second situation.

## Choosing the signs

We finish by finding a direction giving a nonzero limit
on the original list. Call a nonzero projection \(b\)
**eligible** if it has both lifts or has an attached copy
of \(w\). Only eligible groups can have \(s_b>0\).

Let \(\mathcal F\) consist of those groups with no line
having both signs among the copies different from \(w\).
In such a group each line gives either no retained lifts
or at least two, by step 3. Moreover \(s_b\ge1\) in
**every** direction. Indeed take any line of the group.

* If it contains only one lift type, its reciprocal sum
  is nonzero. Steps 1 and 2 require attached copies of
  \(w\) of both signs.
* If it contains both lift types, \(A,B\) have the same
  strict sign. Equation (3) forces \(R\) to have the
  opposite sign. Either both lifts are retained or at
  least one attached copy of \(w\) is retained.

In particular every group in \(\mathcal F\) is eligible.
Groups outside \(\mathcal F\) always have \(p_b\ge1\).

If \(|\mathcal F|\ge2\), (4) holds. Choose a basis among
\(\mathcal F\) and make a line positive in each basis group.
Ensure at least two retained copies at every projected
coloop outside \(\mathcal F\). The argument in the first
pole case applies verbatim to these prescriptions, now
in all parameters without quotienting by \(b\). It gives
a projected list with no coloops, a contradiction.

Suppose then \(|\mathcal F|\le1\). We record that **at
any eligible group**, prescribing at most one line sign
suffices to obtain
\[
                s_b\ge1,\qquad p_b\ge1,\qquad
                p_b\ge2\ \text{if }b\text{ is a projected coloop}.
                                                                    \tag{5}
\]
Here a projected coloop means a coloop among the distinct
nonzero projections. The assertion holds in \(\mathcal F\)
by choosing a positive line. Otherwise:

1. If some lift occurs with both signs on one line, that
   lift is retained. Make the other lift positive if present.
   With only one lift, make an attached copy of \(w\)
   positive. In that case \(b\) cannot be a projected
   coloop by the original coloop reduction.
2. In the remaining case some line has the two lifts with
   opposite signs, each of a single sign. Such a line has
   \(R\ne0\) by (3). Make an attached copy of \(w\)
   positive. This suffices unless \(b\) is a projected
   coloop needing a second retained copy. If another line
   over \(b\) also has opposite signs, that supplies a
   second copy. If instead there is a line with just one
   sign among the lifts, choose **its** positive sign as
   the sole prescription. The argument for \(\mathcal F\)
   on that line gives (5). The only case left would be a
   projected coloop with a single line of opposite signs
   and \(R\ne0\), excluded by the first pole at minus one.

If at least two groups are eligible, select two, including
the member of \(\mathcal F\) if any. Prescribe (5) at
these and at all further projected coloops, which necessarily
have both lifts. This is possible since two distinct nonzero
binary vectors are independent, and adding further coloops
preserves independence. Now all projected groups are retained,
with at least two copies on each projected coloop. This
gives (4) and projected redundancy. The same proof with
one selection works if just one group is eligible and
\(s_0\ge1\).

If there is no eligible group then every distinct column
is retained, including \(w\) if present. Finally suppose
only \(b\) is eligible and \(s_0=0\). By the second pole
at minus one, **every** line over \(b\) has \(R=0\).
Thus if there are attached copies of \(w\), one is always
retained. If there is a single lift, retain it as well,
giving all distinct columns. If there are two lifts and
either has both signs on one line, make the other positive,
again retaining all distinct columns. Otherwise no line can
use both lifts by (3). The two lifts lie on separate lines,
each of a single sign on its lift and hence each with both
signs at \(w\) by step 1 and (3). This guarantees two
retained copies of \(w\). Make one line positive on its
lift, giving at least two retained lifts by step 3 and
hence projected redundancy and (4).

Every case contradicts identical vanishing, completing the
proof.

## Verification

The [exact examples](../scripts/jones-cycle-directions.py) exercise
both pole arguments. They compute the numerator by summing
spanning edge sets of the original graph and use the full
product of denominators. In both examples the double pole
at \(x=1\) cancels. The residues below are for the local
parameter \(x+1\), which reverses the sign from \(s\) at
\(x=-\exp(s)\).

* Take three paths between two vertices with edge counts
  \(1,2,4\). The monomials on each path are respectively
  \(x,x^{-3},x^2\) at every edge. Here \(A=1,B=-2/3,R=2\).
  The projected group is a coloop and the residue is
  \(2(1-3/2)=-1\).
* Take the eight columns \(1,5,4,4,2,2,3,3\) in binary,
  distinguished vector \(4\), and monomials
  \(x,x^{-3},x^4,x^4,y,y^{-1},xy,(xy)^{-1}\).
  Here \(A=1,B=-1/3,R=1/2\) on the first line.
  At \(x=-1\) the projected triangle has total weight
  \(-1\) at each type, giving \(1-3+3=1\). The residue is
  \(1/2\). The script uses \(y=2\).

~~~sh
python3 -S scripts/jones-cycle-directions.py
python3 -S scripts/jones-near-dimension.py --self-test
~~~

[Lean](../Proofs/JonesCycleHyperplane.lean) checks the cleared
pole identities on a plane, the support count for functionals
taking one on \(w\), and the final dimension implication.
The expansions, binary induction, choices of directions and
knot application are paper proofs.
