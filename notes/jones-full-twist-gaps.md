# Large signed twists separated by arbitrary boundary braids

Take \(M=(12)(34)(56)\), \(Z=(16)(23)(45)\) and
\(F=(\sigma_1\sigma_2)^3\). Apply in execution order
\[
           B_0,F^{k_1},B_1,\ldots,F^{k_r},B_r
\]
to \(M\), closing against \(Z\), where \(r\ge1\).
The \(B_i\) are **arbitrary** braids on the six ends, with
\(L\) letters in total. The integers \(k_j\ne0\) can have
different signs. Knothood is independent of the twist counts.

**Theorem (paper proof).** Check the following just on permutations.

* In \(B_0 M\) and \(B_r^{-1} Z\), every arc runs from the first
  triple to the second.
* Each intermediate \(B_i\) sends the first triple to a set
  meeting both triples.

If
\[
                    6\min_j |k_j|>2L+4r+4,                       \tag{1}
\]
the bracket is nonmonomial. In particular a knot has Jones
polynomial different from one. These hypotheses can be weakened
considerably by the local bound (3) below. If the \(k_j\) all
have one sign, **no intermediate permutation test is needed**,
and the two endpoint tests can be replaced by nonvanishing of
the straight matching coefficients there.

For a fixed list with all positive exponents there is also a
dichotomy without any hypotheses on permutations or sizes:

* One can delete full twists successively from the ends without
  changing the Jones polynomial, until none remain, or
* Jones one is impossible as soon as every twist count is large
  enough, with an effective threshold.

Here the first alternative uses a specific algebraic deletion
rule given below. In particular, if Jones one occurs with the
minimum twist count unbounded it holds for **all** exponent
tuples, including zero and arbitrary signs. Mirroring gives the
negative version. For both signs, (1) precludes an unbounded
minimum under the stated permutation conditions even with no
fixed ratios of increase. The argument avoids the multi-axis
[interpolation grid](jones-twist-loci.md).

## The term of minimum twist degree

Use [the six-end projectors](jones-full-twist-chain.md#separating-the-two-blocks).
With \(q=A^{-2},\,\delta=-q-q^{-1},\, S=q^2+q^{-2},\, D=1+S\),
the bracket action omitting the crossing phases satisfies
\[
 F^k=P+q^{6k}Q,\quad P=p\pi,\quad Q=1-P,\qquad
 Dp=(-\delta,1,1,-\delta,D)^t .
\]
Here \(\pi\) takes the last coordinate in the order
\(11,12,21,22,I\). Pair reflected matchings by
\(\delta^{\#\rm circles-1}\), using the involution \(q\mapsto q^{-1}\)
on the first argument. Then \(\langle p,x\rangle=S\pi(x)\)
by gluing the five diagrams. The two projectors are self-adjoint
and a braid has adjoint its inverse. Each generator with the
crossing phase removed is \(1+qE_i\) with self-adjoint \(E_i\)
and \(E_i^2=\delta E_i\).

Mirror all crossings if necessary so some \(k_j>0\).
Factor \(q^{6\sum_{k_j<0}k_j}\) out of the bracket. At a positive
slot take \(P\), at a negative slot \(Q\), calling the resulting
scalar \(H\). At slot \(j\) the opposite choice costs an extra
factor \(q^{6|k_j|}\).

Cut at the \(u\ge1\) positive slots. The intervals
\(C_0,\ldots,C_u\) consist of ordinary words joined by \(Q\)'s.
Set
\[
 f_0=\pi(C_0M),\qquad f_u=\overline{\pi(C_u^\dagger Z)},\qquad
 f_i=\pi(C_i p)\quad(0<i<u).
\]
In this notation \(C x\) means executing the whole interval on
\(x\). The rank-one factorization gives
\[
                              H=S\prod_{i=0}^u f_i .              \tag{2}
\]
The only denominators are powers of \(D\), so a nonzero \(H\)
cannot be a monomial. It vanishes where \(q^4=-1\), since there
\(S=0,\ D=1\). This zero need not be a zero of the full bracket.

## Why the leading choice cannot vanish

First take all powers positive. Every interior factor is nonzero
because \(D\pi(B_i p)\) evaluates to \(3,-1,1,-3\) at \(q=1\)
according as \(3,2,1,0\) ends stay in the top triple.
See the [permutation calculation](jones-periodic-triple-twists.md#at-one-and-at-every-prime).
For either endpoint its coefficient at one has magnitude one
for three through strings and is zero for one through string.
Thus the two nonvanishing conditions on the endpoint polynomials
suffice.

If \(\pi(B_0 M)=0\), the first full twist acts on that input
by \(q^{6k_1}\) and can be dropped, merging the adjacent words.
The same applies at the last slot using the adjoint. For a knot
the scalar introduced is exactly canceled by normalization.
Indeed there is just one through string at such an end by the
calculation at one, so two ends of the triple lie on the same
arc with opposite orientations. The mixed-orientation normalization
is \(q^{-6k_j}\) by the [twist formula](jones-twist-loci.md#laurent-interpolation).
Repeat until both endpoint factors are nonzero or there are
no slots left. Every deletion works for **any** integer power.
This proves the deletion assertion once we have (1) for the
remaining word. A geometric interpretation of a zero endpoint
is precisely the open [cap disk question](jones-zero-through.md).

For arbitrary signs assume the permutation conditions. Expand
every \(Q=1-P\) in \(H\). The term containing only \(P\)'s
now has a pole of order exactly \(r-1\) at a primitive cube
root of \(q\) when \(r>1\). Indeed \(D\) has a simple zero
there and \(S=-1\). Both endpoints and each \(D\pi(B_i p)\)
are integral Laurent polynomials with value \(\pm1\) at one.
None can vanish at that root since \(\Phi_3(1)=3\). Every
other term still has some \(P\) and has denominator dividing
\(D^{r-2}\), by the same rank-one factorization with fewer cuts.
Consequently \(H\ne0\). For \(r=1\) the nonzero endpoint
calculation suffices directly. The pole argument is used on
a *single* distinguished choice of projectors, before putting
back the shifted terms.

## Local bounds and the first gap

Suppose \(H\ne0\), including cases where this has been checked
directly. Let \(v\) be order at zero, and \(G>0\) the gap
between the first two nonzero terms of \(H\) there. For each
interval define
\[
                 \lambda_i=v(f_i)+2n_i^- ,
\]
where \(n_i^-\) counts negative letters of ordinary words in
that interval. Each \(\lambda_i\ge0\). In fact \(p,P,Q\) are
regular at zero, a positive crossing has entries of valuation
at least zero and a negative one at least \(-2\). At the output
use \(\langle Z,\cdot\rangle/S\), regular since there are at
most three circles. Let \(c_j\) be the sum of the two neighboring
losses for a positive slot, or the loss of its containing
interval for a negative slot.

**Local bound.** The first two terms of \(H\) survive, up to
the initial common shift, provided
\[
                        6|k_j|>G+c_j\quad\text{for all }j.          \tag{3}
\]
With just \(6|k_j|>c_j\) the first term survives. If there are
both signs one can also apply the latter test to the mirror
to certify the exact span.

Indeed for a nonempty set \(J\) of opposite choices, mark the
intervals touching those slots, counting an interval only once.
All unmarked factors in (2) are unchanged. The marked intervals
can split and join, but the valuation of their replacement
factors is at least \(-2\) times the number of their negative
letters in total. If no \(P\)'s remain this still holds, using
the entire pairing divided by \(S\). Its relative order after
the shifts is therefore at least
\[
        6\sum_{j\in J}|k_j|-\sum_{i\ \rm marked}\lambda_i
           \ \ge\ \sum_{j\in J}(6|k_j|-c_j).
\]
This proves (3), including for disconnected sets of changes.

To compute \(G\), clear \(D^{d_i}\) in each \(f_i\), where \(d_i\)
counts the internal \(Q\)'s plus one for an interior interval.
Then \(\sum d_i=r-1\). Put \(N_i=D^{d_i}f_i\). Its support lies
in
\[
           [-2n_i^- -2d_i,\ 2n_i^+ +2d_i],
\]
where \(n_i^+\) counts ordinary positive letters. This follows
from the entries of \(Dp,DQ\), also for the conjugated adjoint.
In particular \(\lambda_i+\operatorname{span}(N_i)\le
2(n_i^-+n_i^+)+4d_i\).

Shift the polynomials \(N_i,S,D\) to have nonzero constant
coefficients. Denote the distinct shifted polynomials by \(b\)
and their multiplicities by \(m_b\), counting \(D\) with
multiplicity \(-(r-1)\). The logarithmic derivative
\[
          qH'/H-v(H)=\sum_b m_b\,q b'/b
\]
has order exactly \(G\) in characteristic zero. It is nonzero by
the zero at \(q^4=-1\). Clearing **one copy** of each distinct
denominator bounds \(G\) by the sum of the distinct degrees.
For fixed types of intervals this bound is independent of
their multiplicities. Even counting all the \(N_i\) separately
gives
\[
         G+c_j\le 8+\sum_i(\operatorname{span}(N_i)+\lambda_i)
                  \le 2L+4r+4 .
\]
This proves (1).

## Example

Run the [checker](../scripts/jones-full-twist-gaps.py) with

~~~sh
python3 -S scripts/jones-full-twist-gaps.py '[[2,4,3],2,[3],-2,[3],2,[-3]]'
python3 -S scripts/jones-full-twist-gaps.py --self-test
~~~

For these words and signs, (3) only requires the three magnitudes
to be at least two. At \(2,-2,2\) the raw bracket starts with
\(q^{-10}+2q^{-4}\), and its highest term is \(q^{26}\).
The output at infinity uses the degree in \(q^{-1}\).
The checker uses neither interpolation nor expansion of any
full twist outside the fixed example tests. Failure to certify
a second term or a positive span leaves the question open.
