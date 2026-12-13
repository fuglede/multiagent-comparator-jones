# Short gaps forced by the two ends of the three-state trace

We use the [integer-line presentation](four-strand-parabolic-line.md)
for the parabolic four-braid problem. Write
\[
  \beta=a_{i_1}^{k_1}\cdots a_{i_m}^{k_m} S,\qquad
  a_i=v^i a v^{-i},\qquad S=v\ \text{or}\ \Delta ,
\]
with each \(k_j\ne0\). The sum of the powers is 1 for \(v\) and
\(-3\) or \(-5\) for \(\Delta\). Continue the data by
\(k_{j+m}=k_j,\ i_{j+m}=\alpha(i_j)\), where \(\alpha(i)=1+i\)
for \(v\) and \(1-i\) for \(\Delta\). Set
\[
   d_j=i_{j+1}-i_j,\qquad D_j=|d_j|.
\]
A position is monotone if the signs of \(d_{j-1},d_j\) agree.
Otherwise it is a turn.

**Theorem.** Suppose all \(D_j\ge3\) and the closure is a knot
with Jones polynomial one. For **each** \(\epsilon=1,-1\) do
the following.

1. Mark the monotone positions with \(k_j=\epsilon\). Group
   consecutive marked positions connected by jumps of magnitude
   **exactly three**, taking maximal groups, including singletons.
2. Give a group of size \(n\) the weight
   \[
     \mu(n)=\begin{cases}
        2 & n=2,\\
        1 & n>2,\ n\equiv2\bmod3,\\
        0 & \text{otherwise}.
     \end{cases}
   \]

There must be **two distinct groups of positive weight** joined
by a stretch of consecutive marked positions for which
\[
     \sum_{\text{jumps between the two groups}} (D_j-3)
                 \ \le\ \mu(n_1)+\mu(n_2)\ \le\ 4 .                \tag{1}
\]
Include the jumps into and out of any intervening groups.
One can require the groups between the indicated two to have
weight zero.

In particular the trace rules out all words with every jump
of magnitude at least four, regardless of length and exponents.
Even with jumps of magnitude three, one needs at least four
consecutive monotone \(+1\) powers and another four consecutive
monotone \(-1\) powers. Each stretch needs two separate jumps of
magnitude three with a jump of magnitude four through seven
in between. Thus \(m\ge10\) for translation and \(m\ge9\) for
reflection. Translation has at least two turns, since the jumps
sum to 1. Reflection has at least one, since jump signs reverse
after a period. These observations also ensure the marked stretches
are linear even across the seam.

## A second expansion of the same trace

Put \(y=-t,\ x=1/y\). Use states \(+,0,-\), read as \(1,0,-1\).
Over \(\mathbb Q(y)\) put
\[
 V=\operatorname{diag}(y,1,y^{-1}),\quad
 A_k=I+\mathbf1 (c_k,C_k,c_k),\qquad
 c_k=\frac{y^k-1}{2-y-y^{-1}},\quad C_k=-(y+y^{-1})c_k,
\]
where \(\mathbf1\) is the all-ones column. Take \(P=I\) for translation
and the permutation interchanging \(+,-\) for reflection. The required
trace identity is
\[
 \operatorname{tr}(A_{k_1}V^{d_1}\cdots A_{k_m}V^{d_m}P)
 =\begin{cases}1+y+y^{-1}& S=v,\\ 1&S=\Delta.\end{cases}            \tag{2}
\]
Indeed the row in \(A_k-I\) paired with \(V^d\mathbf1\) is
\((y^k-1)F_d\) for the [line pairing](four-strand-parabolic-line.md#one-scalar-for-every-distance).
Expanding the product reproduces precisely the nonempty subset
sum there, since \(PV^d=V^{-d}P\) for reflection and \(P\mathbf1=\mathbf1\).
The term with no selection gives the right hand side. In particular
the sign of the reflected trace has been removed. Replacing \(y\)
by \(1/y\) in (2) is equivalent to negating all the \(k_j\) and
interchanging states \(+,-\) everywhere. We prove (1) at infinity
for \(\epsilon=1\). This gives both ends.

Assign a state \(s_j\) to each jump, with \(s_0=P(s_m)\).
Its summand in the trace is
\[
             \prod_j (A_{k_j})_{s_{j-1},s_j}\ y^{d_j s_j}.
\]
Divide through by the summand with all \(s_j=\operatorname{sgn}d_j\),
called the reference states. At a turn its matrix entry is \(c_k\),
and at a monotone position it is \(1+c_k\). Both have degree at
least \(-1\) in \(y\). Thus the reference summand has degree
at least \(2m\). We measure the remaining orders in \(x\), with
positive order denoting a loss of degree.

An edge can retain its reference state, take state zero, or
flip to the opposite nonzero state. Resetting any flipped edge
to its reference state improves the degree by at least
\(2D_j-2\). The diagonal factor \(V^{d_j}\) gains \(2D_j\).
At either endpoint the ratio of \(c_k\) to \(1+c_k\) or its
inverse can cost at most one degree. Entries involving a zero
state are insensitive to this flip. This also gives the bound
when both ends of a jump represent one position.

## The exact weights of zero states

For the moment suppose there are no flips. Write
\[
 r_j=\begin{cases}
 1 &\text{turn},\\
 c_{k_j}/(1+c_{k_j}) &\text{monotone},
 \end{cases}
 \quad
 b_j=\begin{cases}
 1&\text{marked},\\
 -1&\text{monotone with }k_j<0,\\
 0&\text{otherwise}.
 \end{cases}
\]
Then \(r_j\sim x^{-b_j}\) with leading coefficient 1. At a marked
position \(r_j=y\) exactly. Direct division by the reference
summand gives one factor per zero edge and one extra factor
per vertex between two zero edges,
\[
 t_j=-(y+y^{-1})x^{D_j}r_j r_{j+1},\qquad
 u_j=\frac{1+1/C_{k_j}}{r_j}.                                     \tag{3}
\]
For example, the product of the two separate changes at a vertex
uses the two off-diagonal entries instead of the \(00\) entry.
Their correction factor is \(u_j\).

The order of \(t_j\) is \(D_j-1-b_j-b_{j+1}\) and its leading
coefficient is \(-1\). Every \(u_j\) has nonnegative order and
positive leading coefficient. In fact \(1+1/C_k\) starts with
1 for \(k>0\) and with \(x\) or \(2x\) for \(k<0\), according as
\(k=-1\) or \(k<-1\). Precisely the edges internal to a group have
order zero in (3). There, and at its marked vertices, the factors
are
\[
                 t=-(1+x^2),\qquad u=\frac{x+x^2}{1+x^2}.
\]

## Summing a group, including its boundary conditions

Fix the zero choices outside the group. Write \(a,b\in\{0,1\}\)
for whether the edges on the left and right are zero. Sum over
all internal choices, including the \(u\) factors at the two ends.
The result is entry \(ab\) of
\[
  H_n=T^{n-1}J,\qquad
  T=\begin{pmatrix}1&t\\1&tu\end{pmatrix},\qquad
  J=\begin{pmatrix}1&1\\1&u\end{pmatrix}.                           \tag{4}
\]
Indeed each step pays \(t\) for the next zero and \(u\) if the
previous edge was zero too. \(J\) supplies just the last interaction.
This works for \(n=1\). The matrix is symmetric by reversal.

The table gives the **first nonzero term**, after taking out
\((-1)^h\) in each row.

| Size \(n\) | \(00\) | \(01,10\) | \(11\) |
|---|---:|---:|---:|
| \(3h+1\) | \(1\) | \(1\) | \((h+1)x\) |
| \(3h+2\) | \(-hx\) if \(h>0\), otherwise \(-x^2\) | \(1\) | \(1\) |
| \(3h+3\) | \(-1\) | \(-(h+1)x\) | \(1\) |

Indeed \(T^3=-I+x\left(\begin{smallmatrix}1&1\\-1&2\end{smallmatrix}\right)
+O(x^2)\). Multiply its \(h\)-th power by \(J,TJ,T^2J\) as
appropriate. The exceptional entry is \(1+t=-x^2\) exactly.
In particular \(H_n(0,0)\), meaning entry \(00\), has order
\(\mu(n)\). Turning on just one external zero reverses its leading
sign exactly for positive weight.

## Why the leading terms cannot cancel in the absence of (1)

Suppose (1) fails. Group the trace sum as follows.

* Specify the flipped edges and the zero choices on **external**
  edges, meaning every edge outside group interiors.
* In groups incident to a flip (including internal flips), specify
  all the other internal states individually. In all other groups
  perform (4).

Every resulting term is nonzero. Its order can be computed by
resetting the flips first, using (3) and (4), then charging the
loss for the flips. This charge is independent of the choices
summed in (4), because both endpoints of every flip were left
unsummed. In particular all costs are nonnegative. The term
with no specified changes has order
\(M=\sum\mu(n)\le m\). Call its leading sign the base sign.

Consider a term of minimum order. We show its leading sign is
the base sign.

Use the groups as vertices of paths. Join two successive groups
if a changed external edge directly connects them. A changed
external edge with just one marked endpoint belongs to that
endpoint's group as a pendant edge. Edges between unmarked
positions can be treated separately. Different components may
touch the same **unmarked** vertex. At such a vertex, interactions
of two zeros are of nonnegative order and do not couple the signs.

Reset every change in a component, resumming all its groups with
entry \(00\). The new cost in that component is the sum of its
weights. In the old term one must pay at least

* \(D_j-3\) for each edge between groups of the component,
* one for each changed pendant edge,
* \(2D_j-2\) in place of its edge cost for any flip, also for
  internal flips.

For the comparison, first discard flips globally
by the following simultaneous operation. Reset all components
containing flips and all flips on edges between unmarked positions,
retaining all other changes. Resetting the flips first gains the
stated bounds regardless of their neighbors. With no flips left,
removing the other changes in those components can only discard
nonnegative costs outside them. Then the same comparison applies
to each remaining component separately. This avoids assigning a
shared diagonal factor to one of two adjacent flips.

In a component with at least two positive weights, the costs
between each successive pair of positive weights strictly exceed
their sum, by the failure of (1). These intervals are edge-disjoint,
so resetting such a component strictly improves the order. A
component with at most one positive weight has total weight at
most two, whereas even one flip costs at least four. Thus the
simultaneous operation strictly improves any term with flips.
We have proved there are no flips in a minimum. A zero between
unmarked positions can now simply be removed. Every component
with changes in a minimum has exactly one positive weight, and
at most two external zeros since each costs at least one.

At least one external zero touches the positive-weight group,
or resetting the component saves its entire external cost with
no increase in any group. With only one external zero the two
sign reversals, at that group and at the edge, cancel. The other
endpoint, if marked, has weight zero and only a single contact.

Suppose there are two external zeros. The weight must be two,
each edge cost one, and all the group entries in this component
must have order zero. Keep just an edge touching the positive-weight
group. Its other endpoint must lie in a group of size \(3h+3\).
Otherwise this single change costs only one, strictly improving the
term. Removing an edge cannot increase the unmarked interaction
cost. Since a \(3h+3\) group with a single contact costs one extra,
it must originally have had **both** contacts. Its \(11\) entry
reverses the sign from \(00\). Consequently there are two group
sign reversals and two negative edge factors, again giving the
base sign.

All terms of minimum order therefore have the same leading sign.
The normalized sum has order at most \(M\le m\). The left hand
side of (2) has degree at least \(2m-M\ge m\), impossible for
reflection and also for translation since then \(m\ge2\).
This proves the theorem.

## Verification boundary

[FourStrandLineSpacing](../Proofs/FourStrandLineSpacing.lean)
proves the table modulo \(x^2\) by induction on triples of steps,
including all four boundary choices in every row. The theorem
`transfer_table` uses the number of internal edges as its
argument to the transfer function. `cancels` characterizes
vanishing of the first and first two coefficients of the \(00\)
entry. `pair_exact` checks the remaining exceptional identity.
The passage to (2), grouping of states, and proof of (1) above
are paper arguments.
