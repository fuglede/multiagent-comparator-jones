# Complete graphs with trees attached at the pairs

**Theorem (paper).** Suppose every negative crossing of a
classical knot diagram interlaces just two crossings, both
positive. Take as vertices the distinct pairs occurring as
these neighborhoods. We may also choose additional disjoint
pairs of positive crossings, disjoint from the original pairs,
provided that the two members of each are twins. That means
they interlace the same crossings apart from one another.

Join vertices when their pairs interlace. Suppose this graph
consists of a complete graph \(K\) on \(n\ge3\) vertices with
trees attached. Regard the vertices of \(K\) as roots.
Require that the positive crossings outside the selected pairs
are mutually noninterlacing, and that each sees a clique of
vertices. Thus a support using an edge in a tree is just
that edge. Multiple copies are allowed.

For each vertex \(i\) put
\[
 x_i=(2\deg(i)+l_i+\chi_i-b_i)/2,\qquad r_i=x_i-1 ,
\]
where \(l_i\) counts the outside positives meeting the pair,
\(\chi_i\) is its internal edge bit and \(b_i\) is the
negative multiplicity, zero on the additional pairs.
At a nonroot \(j\) let \(a_j\) count the outside positives
meeting both \(j\) and its parent. Require
\[
            r_j\ge0,\qquad a_j\le\max(1,2r_j).                  \tag{1}
\]
This holds **automatically on additional pairs** since
\(\deg(j)\ge1,\ b_j=0,\ l_j\ge a_j\). There is no condition
on the root lengths.

Then **\(V\ne1\)**. More precisely in
\(V(e^h)=1+\sum_{j\ge2} c_jh^j\), if \(c_2=c_3=0\) then
\(c_5<0\).

For example, start with a complete graph on the original
pairs. Any number of [chains of positive twins](jones-pair-octahedron.md#minimum-variation-at-equality)
can attach at any roots, each by its first pair, with
unbounded chain lengths. The terminal square can be taken
as two pairs, the terminal triangle as the pair seen by
the preceding vertex and a remaining singleton. More generally
every outside component on at most four crossings that sees
just one original pair can be used by the
[leaf substitution](jones-sparse-triangle.md#a-new-leaf-in-the-binary-calculation).
These attachments allow interlacing among the original outside
positives, extending [the complete graph theorem](jones-complete-pairs.md).

## Preparation

An additional pair can be made into an ordinary pair by
[inserting two canceling crossings](jones-pair-twins.md#promoting-twins)
interlacing just its members. The insertion leaves all other
interlacements unchanged and new positives have singleton
supports. We may do this for all additional pairs, preserving
the polynomial and every \(x_i\). The binary bipartition
now gives zero or odd edge lengths \(a\), and (1) gives
\[
           0\le Q_a\le3r_j^2,\qquad
           Q_0=0,\quad Q_a=3(a^2-1)/4\ \ (a>0)
                                                                    \tag{2}
\]
on the edge to \(j\). Work with the summand containing the
pairs and discard isolated crossings.

Write \(m=\binom n2,\ t=\binom n3\), counting only the
complete graph. All sums indexed by \(j\) alone below are
over nonroots. Put
\[
        v=\sum_j r_j,\qquad w=\sum_j r_j^2,\qquad
        d_k=\sum_{i\in K}x_i^k-\sum_{p=0}^{n-1}p^k .
\]
When \(c_2=c_3=0\), the [two counts](jones-sparse-triangle.md#the-two-ways-to-pay-for-a-triangle)
on the entire graph, which has no nonedge inside a support,
give
\[
          d_1=-v,\qquad d_2=-2v-w,\qquad
          \sum_{\text{all vertices }i}\binom{x_i}2=t.           \tag{3}
\]
Indeed each nonroot adds one edge and no triangles.

Let \(A_4,A_5\) be the right sides of
[the complete graph identities](jones-complete-pairs.md#the-formulas)
on \(K\), using its actual \(x_i\) and the edge and triple
counts on \(K\). Use these expressions even when (3) makes
the first two moments on \(K\) differ from the reference list.
Tree edges do not contribute to any of these support counts.

## Exact coefficients with branches

For \(j\) with parent \(i\) define
\[
 \begin{aligned}
 P(r)&=r(r^3+15r^2+45r+49),\\
 E_{ij}&=-12r_i r_j(5+r_i+r_j)+(2-a_j+2r_i+2r_j)Q_{a_j}.
 \end{aligned}
\]
Write \(\mathcal F\) for the forest obtained by deleting the
edges inside \(K\), keeping the roots. Under (3) we claim
\[
\begin{split}
 c_4={}& A_4-6v^2-2\sum_j r_j(r_j+3)^2
            +\sum_{i\to j}(Q_{a_j}-12r_i r_j),\\
 c_5={}& A_5-12tv-30v^2-12vw-\sum_j P(r_j)\\
       &+\sum_{i\to j}E_{ij}
           +24\sum_{i\to j,\ i\in K} r_j(x_i+v)
           -24\sum_{i-j-k\text{ in }\mathcal F} r_i r_k .       \tag{4}
\end{split}
\]
Here \(i\to j\) denotes parent to child, and each two-edge
path is counted once up to reversal. The formula needs no
sign or length restriction (1).

### Starting with a complete graph

Use \(\Phi_k=[h^k]\log V(e^h)\), allowing the first two
invariants to vary. Without the trees these coefficients are
\[
 \begin{split}
 \Phi_2&=-3d_1,\qquad \Phi_3=-3(d_1+d_2),\\
 \Phi_4&=A_4-\tfrac94d_1-6d_1^2-\tfrac32d_2,\\
 \Phi_5&=A_5+(12t-\tfrac54)d_1-6d_1^2
                         -\tfrac{21}4d_2-12d_1d_2 .             \tag{5}
 \end{split}
\]
To verify this, the [changes of supports](jones-complete-pairs.md#changing-the-supports)
start in order four, so they apply unchanged to the logarithm.
They used no moment hypothesis. It suffices to check (5)
with one full support, using the
[two character products](jones-complete-pairs.md#changing-the-vertex-lengths).

Here are explicit expansion details. Write \(z=x_i-n+1\)
so that \(p=1-2z\). The coefficients of the logarithms
of \(F_p(0),F_p(1)\), respectively, are

| Order | Trivial character | Nontrivial character |
|---:|:---|:---|
| 1 | \(3\) | \(1\) |
| 2 | \(-3+3z\) | \(1-z\) |
| 3 | \(6-9z+3z^2\) | \(z-z^2\) |
| 4 | \(-47/4+93z/4-27z^2/2+2z^3\) | \(-5/12+7z/12+z^2/2-2z^3/3\) |
| 5 | \(49/2-243z/4+201z^2/4-15z^3+z^4\) | \(-11z/12+19z^2/12-z^3/3-z^4/3\) |

Sum the columns over the roots to get \(L_0,L_1\) and put
\(D=L_0-L_1\). With \(X=-e^h,\ q=2-X-X^{-1}\), the logarithm
is
\[
          L_1+\log\left(1+\frac{X^2}{X-1}(e^D-1)\right).
\]
Subtract the value on the reference list. In the table replace
each difference of sums of \(z^j\) by
\(\sum_{k=1}^j\binom jk(1-n)^{j-k}d_k\). Expanding the last
display gives (5), with \(-2d_3\) and \(d_3-d_4\) included
in \(A_4,A_5\), respectively. Only \(d_1^2,d_1d_2\) can
occur nonlinearly since changing the \(k\)-th moment first
affects order \(k+1\).
The [calculation](../scripts/jones-complete-trees.py) checks
this expansion by interpolation. The order-\(j\) coefficient
is a polynomial of degree at most \(j\) in \(n\), since a
power sum of order \(k\) on the reference list has degree
\(k+1\). Hence \(n=0,\ldots,5\) suffice, treating the \(d_k\)
as formal inputs. For each \(n\) one needs only the zero
input, the four unit vectors, twice the first, and the sum
of the first two.

### Adding one leaf

Maintain the vertex parameters \(x_i\) at their final values
while adding edges outwards from \(K\). As usual
\(C=(1-X^2)/q,\ H=C+X^2,\ B=(q-1)C,\ L=H(1-X^{-2})\).
For a new leaf \(j\) at \(i\) put \(r=r_j,\ a=a_j,\ Q=Q_a\).
Summing the leaf gives two weights at its parent, including
the extra power \(X^{-2-a}\) there when the parent is active.
By the [leaf matrix](jones-sparse-cycles.md#leaf-and-cycle-matrices)
these weights are
\[
 U=H+B e^{2rh},\qquad V_1=U+L(e^{2rh}-1)+\epsilon_a e^{2rh},
\]
where \(\epsilon_0=0\) and
\(\epsilon_a=C X^{-2-a}(X^a+X^{-a}-X-X^{-1})\) otherwise.
The new logarithm is the old one evaluated at
\(x_i+\theta\) in place of \(x_i\), plus \(\ell=\log U\),
where \(\theta=\log(V_1/U)/(2h)\). This is an identity of
formal series. In the old sum \(x_i\) occurs only in a factor
\(e^{2x_i h}\) on active colors.

Writing subscripts for series coefficients gives
\[
 \begin{array}{ll}
 \ell_2=-3r, & \theta_1=2r,\\
 \ell_3=-3r^2-3r, & \theta_2=2r^2+r-Q/3,\\
 \ell_4=-2r^3-15r^2/2-9r/4,
   &\theta_3=(4r^3+9r^2+4r+(1+a-2r)Q)/3,\\
 \ell_5=-r^4-11r^3-45r^2/4-5r/4 .
 \end{array}                                                     \tag{6}
\]
There is no linear term in \(\ell\) and \(\theta\) has zero
constant term. The changes at orders two and three are
\(-3r,-3(r^2+3r)\), respectively. Thus at any old vertex
of value \(x\) we have
\(\partial_x\Phi_2=-3,\ \partial_x\Phi_3=-3(1+2x)\).

The change at degree four is
\[
 \ell_4-3\theta_2-3(1+2x_i)\theta_1
       =-2r(r+3)^2-\tfrac94r-\tfrac32(r^2+2r)
                             +Q-12r_i r .
\]
Together with (5), this gives the derivative needed at the
next step, now at any vertex \(i\) already present,
\[
 \partial_{x_i}\Phi_4
    =-6x_i^2-15x_i-\tfrac94
      +12\left({\bf1}_{i\in K}(x_i-d_1)
                    -\sum_{k\sim_{\mathcal F}i} r_k\right).
\]
Only the children already added enter the sum, together with
the parent if \(i\) has one. The order-five change is
\[
 \begin{split}
 &\ell_5-3\theta_3-3(1+2x_i)\theta_2-3\theta_1^2
                              +\theta_1\partial_{x_i}\Phi_4\\
 &\quad=-P(r)-\tfrac{47}4r-\tfrac{21}4r^2+E_{ij}
      +24r\left({\bf1}_{i\in K}(x_i-d_1)
                    -\sum_{k\sim_{\mathcal F}i}r_k\right).
 \end{split}
\]
In particular a two-edge path contributes when its last
vertex is added. Sum these changes, use (3) in (5), and
observe that the two low coefficients vanish, so
\(c_4=\Phi_4,\ c_5=\Phi_5\). This proves (4).

## Bounding the change in the complete graph estimate

We show
\[
                            A_5<\tfrac{81}{10}t v.               \tag{7}
\]
Use the [fourth moment bound](jones-complete-pairs.md#why-the-fifth-coefficient-is-negative)
on the \(n\) root values, with their actual mean \(M'\) and
variance \(s'^2\). Put \(\mu=v/n,\ M=(n-1)/2,\ s^2=(n^2-1)/12\).
Equation (3) and \(w\ge v\) give
\[
  M'=M-\mu,\qquad
  s'^2=s^2+(n-3)\mu-w/n-\mu^2\le s^2+(n-4)\mu-\mu^2 .
\]
The two bounds (4), (5) in the linked proof still hold with
\(M'\) in the fourth powers, since the positive thresholds
\(D\) there only increase. In the last vertex estimate the
sum of squares can only decrease. Thus relative to the
strictly negative bound in that proof we need only charge
the change in the last two terms of its moment identity (6).
That change in the upper bound is
\[
              n\left(\tfrac{261}{80}(s'^4-s^4)
                          +\tfrac{63}{160}(M^4-M'^4)\right).
\]
Indeed the pair and triple coefficients in that proof are
\(3n/32\) and \(3n/20\).

By convexity \(M^4-M'^4\le4M^3\mu\). With \(a=(n-4)_+\)
we have
\[
        s'^4-s^4\le\mu\left(2s^2a+4a^3/27\right)
                      \le\mu(n^2-1)a/3.
\]
Only \(\mu<a\) needs checking, when expansion of
\((s^2+\mu(a-\mu))^2\) and
\(\mu(a-\mu)^2\le4a^3/27\) suffice.
Using \((n+1)a\le n(n-2)\) and
\((n-1)^2\le4n(n-2)/3\) now gives a charge of at most
\[
 \left(\tfrac{87}{80}+\tfrac{21}{80}\right)n(n-1)(n-2)v
                       =\tfrac{81}{10}tv ,
\]
proving (7).

## Bounding the trees

Consider the parent edge \(i\to j\) and use \(R=r_i,\ r=r_j\).

* For \(i\in K\) we have
  \[
       E_{ij}+24r x_i
           \le6r^2(1+r)+24r+3r(3+r)^2\le P(r).
  \]
  Indeed the \(R\)-dependent terms are
  \(-12rR(R+3+r)+2RQ_{a_j}\). For \(R\ge0\) they are
  nonpositive by (2). For \(R<0\) discard the last term
  and complete the square. The second inequality reduces
  to \(r(r^3+6r^2+21r-2)\ge0\), using integrality.
* For \(i\notin K\) we have \(R\ge0\), so
  \(E_{ij}\le6r^2(1+r)\le P(r)-98r\). The second inequality
  holds at zero and follows at \(r\ge1\) from
  \(r^3+9r^2+39r+49\ge98\).

The two-edge path term in (4) can be positive only when
one end is a root with \(r_i=-s<0\), the other a grandchild
with value \(r\ge0\). By (3), \(t\ge s(s-1)/2\), so
\[
                  24sr\le(98+\tfrac{18}{5}t)r
\]
since \(9s^2-129s+490>0\). Each grandchild uses the saving
of \(98r\) just once. The remaining part costs at most
\(18tv/5\) in all. Finally the part \(24v r_j\) on edges
out of the roots sums to at most \(24v^2\). Equation (4)
gives
\[
             c_5\le A_5-\tfrac{42}{5}tv-6v^2-12vw<0
\]
by (7), finishing the proof.

## A 39-crossing example and checks

Use four pairs with \(x=(0,1,1,3)\), one positive on all
four pairs and two further positives on the first two.
Attach a square of positive crossings by two opposite
vertices at the fourth pair. This adds a formal leaf
with \(x=2\). The negative multiplicities are \(9,7,5,3\),
and both equations (3) hold. The complete graph term
\(A_4\) is 62. The tree correction is \(-6-32-24=-62\).
The full polynomial therefore satisfies
\[
                        V(e^h)=1-576h^5+O(h^6).
\]

The [checker](../scripts/jones-complete-trees.py) gives the
classical word, checks planarity, and verifies this coefficient
against the full binary sum. It also compares (4) with the
exact two-entry recursion on six further diagrams. These include
an edge with three extra positives, branching at a root and
an eleven-edge chain attached at a negative value of \(x_i\).

On diagrams where the triangle test fails, the
[diagram interface](../scripts/jones-sparse-cycles.py) tries
this theorem when the original graph on pairs already has a
complete graph left after pruning leaves. It adds positive
twins on the trees only, starting at each attachment and
preferring twins of highest degree. Each successful choice
is checked against the graph, support and length conditions.
The test can miss a different choice of twins. Reported
promoted pairs use one-based crossing names on the summand.

The [Lean module](../Proofs/JonesCompleteTrees.lean) checks
the leaf substitutions, variance inequalities, tree estimates
and final comparison. The color and diagram arguments are
paper proofs.

~~~sh
python3 -S scripts/jones-complete-trees.py
lean Proofs/JonesCompleteTrees.lean
~~~
