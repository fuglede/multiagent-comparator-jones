# Recovering the possible matrices for a fixed arc placement

This makes the [bounded-intersection finiteness proof](four-strand-bounded-arcs.md)
effective. Given a four-braid \(g\), prescribe the image of the first
standard arc to be its image under \(g\). Assume the endpoint sets
differ, as required for a four-cycle.

**Output (paper algorithm).** A finite list of four-braids with the
prescribed placement, knot closure and Jones polynomial one, containing
a representative of every possible reduced Burau matrix up to conjugation
by a braid matrix. Repetitions are allowed. Under four-strand Burau
faithfulness the list then covers all braid conjugacy classes with
the given data.

The [companion code](../scripts/four-strand-disk-descent.py) implements
the two disk-stabilizer steps, word recognition and the degree bounds.
The rest of this note is a termination and correctness argument for
the algorithm. The code does not implement the whole procedure.

## 1. Recognize a disk matrix by peeling off powers

Use \(y=-t,\ x=e_1,\ V=x^\perp,\ C,R,\Gamma\) as in the
[degree lemma](four-strand-bounded-arcs.md#a-degree-lemma-for-the-disk-stabilizer).
The following test requires only integer Laurent arithmetic. Reject
entries outside the Laurent ring. To recover
\[
             S=C^p R C^{i_1}\cdots R C^q
\]
first check for a pure \(C\)-power. Otherwise, if there are \(r>0\)
involutions in reduced form, all four entries are nonzero and
\[
  p=\max(\deg S_{11},\deg S_{12}-2)
       -\max(\deg S_{21}+2,\deg S_{22}).
\]
Indeed in \(D S D^{-1}\), \(D=\operatorname{diag}(y^{-2},1)\),
apply the product to each coordinate column starting on the right.
The first \(R\) produces two coordinates of equal degree. Each
nonzero internal power separates the degrees and the next \(R\)
ties them again. Thus in each column only \(C^p\) gives the final
difference. Now multiply on the left by \(R C^{-p}\) and repeat.
Reject a zero internal exponent. Stop after at most
\(\lfloor\operatorname{span}(S_{22})/2\rfloor\) steps by the
[open degree count](four-strand-one-pair.md#two-degree-counts).
If no pure \(C\)-power remains, reject. Every successful test
supplies a word by reversing these identities.

For application, fix \(w,M\) and a candidate matrix \(B\) with
\(B x=(-1)^M y^L G_g x\), where \(G_g\) denotes the matrix of \(g\).
Test the plane matrix \(S=t^{-2M}(G_g^{-1}B)|_V\). If its word
has \(r\equiv M\bmod 2\), replace \(C,R\) by \(c,U\), obtaining
a word \(W_0\). The proposed lift is
\[
                 \beta=g a^{L-M} U^{M-r} W_0 .                 \tag{1}
\]
The even power restores the central factor. For a genuine solution
the word reduction in the stabilizer gives exactly these exponents
by the peeling argument. Always test the recovered word for the
given matrix, writhe, four-cycle permutation and unit Jones by the
[trace equation](four-strand-trace-formula.md). Its placement is
automatic from (1).

## 2. Bound degree loss, or produce a braid scaling one line

Given a nonzero rational column \(v\) in \(V\), clear denominators.
The [degree lemma](four-strand-bounded-arcs.md#a-degree-lemma-for-the-disk-stabilizer)
uses one forced path on the column. It gives the following algorithm.
Write \(b\) for the infinity degree there and
\(\delta(S,v)=b(S)+b(v)-b(Sv)\).

* A coordinate line gives an eigenline immediately. Otherwise let
  \(q=\deg v_2-\deg v_1+2\). For any rightmost power other than
  \(C^q\), or for a pure power, loss is at most \(|q|\). This also
  holds for \(C^q\) followed by \(R\) if the top coefficients of
  \(v_1,v_2\) differ. After the first step \(q=0\) is forbidden
  at an internal position.
* Continue only in the remaining case by applying \(R C^q\).
  Add \(1+\max(q,0)+b(v)-b(R C^q v)\) to the accumulated loss.
  Keep the maximum over the accumulated loss plus \(|q|\)
  **before** each step, covering every possible earlier stop.
  This works by
  \(\delta(AB,v)\le\delta(A,Bv)+\delta(B,v)\).
* Normalize the column by \(y^{-b(v)}\) to test repetition after
  the first step. If a column repeats, the repeating powers are
  all \(1\) or all \(-1\), by the proof of the lemma. The repeated
  column lies on an \(\Omega=C^{-1}R\) eigenline in the first case.
  Apply \(C^{-1}\) to put it on such a line in the second case.

This terminates. If a step produces equal degrees the next forced
exponent is zero. Otherwise the two-place height cannot increase,
and the finite-column argument in the lemma applies. Thus the
output is either a valid bound or an explicit transformation into
one of the two eigenbases.

Use this on an orthogonal pair in \(V\). Either both losses are
bounded, or the pair admits **exact** independent scalings by
\(y^{12}\) in the first-arc stabilizer, fixing \(x\). Indeed the
projective sixth-power scalings from the lemma have common scalar
\(1\) or \(y^{-6}\). Square and, if necessary, multiply by \(F^3\)
where the full twist \(F\) acts by \(t^4 I\). This removes the
scalar. Conjugate using the returned word. Inverses give the
negative powers too.

## 3. Fix the trace and the first two columns of the orbit

Loop over \(w=\pm1,\pm3,\pm5\) and the finite \(M\) range from
\(|\rho(p(g))+w-w(g)-6M|\le22\) in the finiteness proof.
Compute the folded trace and required standard trace \(T\).
Reject a nonintegral Laurent trace or \(T(1)\ne-1\).
When \(H_g(-1)=0\), check the parabolic table first, since the
fold at minus one is triangular. Here \(H_g=(1+t)\langle x,G_g x\rangle\).

If \(H_g\ne0\), the phase proof there supplies an effective cutoff
for \(L\). To make this explicit, its contradiction shows that
there is an open rectangle of angles of \(t\) and of an independent
unit phase \(z\) on which \(sF<0\) in
[equation (1)](four-strand-bounded-arcs.md#a-nonzero-arc-pairing-has-bounded-shift)
of that proof, with \(A=zH_g/(1+t)\). This can be found with
rational interval arithmetic. Parametrize each circle by
\((1+iu)/(1-iu)\), enumerate rational boxes of decreasing mesh on
increasing bounded intervals, and clear the positive denominators.
Take a closed subinterval of positive angular length in the first
projection. The chord length gives a computable positive lower
bound \(b_0\) on that length. For \(|L|b_0>2\pi\), the actual phase
\((-1)^M(-t)^L\) traverses the whole circle on that interval,
contradicting the strict sign. Thus only finitely many \(L\) need
be examined.

For \(H_g\ne0\) keep each such \(L\), put \(B'=B\) and prescribe
\(z=B'x=(-1)^M y^L G_g x\). For \(H_g=0\), instead take
\(B'=B_{a^L} B B_{a^{-L}}\), with \(z=(-1)^M G_g x\) independent
of \(L\). Set
\[
 v=z-x\langle x,z\rangle,\qquad
 0\ne u\in\langle x,z\rangle^\perp .
\]
This choice of \(u\) is by rational linear algebra. The
[Gram norm](four-strand-shared-crossing.md#an-integral-norm-determined-by-one-pairing)
gives \(ff^*\) for \(f=\det[x,z,B'z]\). Compute all its factors
\(f\) up to powers of \(y\). For example use polynomial factorization
over the integers after removing monomials, and check each divisor
and sign for the exact norm. If the norm is zero take \(f=0\).

For each such \(f_0\) solve the three linear conditions on \(z_2\)
\[
 \langle x,z_2\rangle=J,\quad
 \langle z,z_2\rangle=\langle x,z\rangle,\quad
 \det[x,z,z_2]=f_0 ,
\]
where \(J=T\langle x,z\rangle-(-t)^w T^*
                  +(-t)^w\langle x,z\rangle^*\).
The coefficient matrix is invertible because the plane of \(x,z\)
is nondegenerate. For \(f_0\ne0\), construct \(B'_0\) on
\(x,z,z_2\) by the companion action with trace \(T\), second
coefficient \((-t)^w T^*\) and determinant \((-t)^w\).
For \(f_0=0\) prescribe \(x\mapsto z\mapsto z_2\) on the plane
and the remaining eigenvalue on \(u\) by the determinant.
Reject inconsistent data, in particular failure of unitarity
or of the prescribed trace and determinant. The normalized matrices
still to test have the form
\[
        B'_j=Q_j B'_0 Q_j^{-1},\qquad Q_j(x,v,u)=(x,v,y^j u),
\]
with \(j=0\) sufficient if \(f_0=0\). Undo the normalization by
\(a^L\) when \(H_g=0\).

## 4. Bound the last parameters or work modulo twelve

Use the input basis \(v,u\) of \(V\), and the output basis \(v',u'\)
given by
\[
 v'=G_g^{-1}(z^\perp\cap\langle x,z\rangle),\qquad u'=G_g^{-1}u,
\]
where the first formula means to choose any fixed nonzero vector
on that line. In the case \(H_g=0\) choose \(v'=G_g^{-1}x\).
Both bases are orthogonal. In these bases write
\[
  t^{-2M}(G_g^{-1} B'_0)|_V =
                       \begin{pmatrix}A&B_0\\C_0&D\end{pmatrix}.
\]
The following computations refer to the **original** \(S\) of step 1,
which must belong to \(\Gamma\). The two bases here are only for
computing degree inequalities. Step 1 tests the matrix in the
standard plane basis.

For a pair \(v,u\) with loss bounds \(b_v,b_u\), there is a known
two-sided bound
\[
 -b_v\le b(Sv)-b(Su)-b(v)+b(u)\le b_u .                        \tag{2}
\]
Similarly use \(S^{-1}\in\Gamma\) for the output pair. All degree
bounds in what follows are effective. Changing coordinates by a
fixed rational matrix \(P\) changes the maximum degree by an amount
in \([-\deg P^{-1},\deg P]\), taking the largest entry degree.
Include the diagonal rescaling in \(P\). Thus (2) bounds the
difference between the maximum degrees of the two columns in the
displayed bases.

### Nonzero pairing

If \(f_0=0\), there is nothing to bound. Otherwise
\[
       S=\begin{pmatrix}A&y^{-j}B_0\\y^j C_0&D\end{pmatrix},
                      \qquad B_0 C_0\ne0 .
\]
The nonzero off-diagonal entries follow from the cyclic basis and
unitarity as in the finiteness proof. The difference of column
degrees is
\[
        \max(\deg A,j+\deg C_0)-\max(-j+\deg B_0,\deg D) .
\]
A bound in (2) therefore leaves a finite interval of \(j\), found
by comparing the affine expressions. The inverse has the same
shape, so either pair of bounded losses suffices. If both pairs
give scalings, it suffices to test \(0\le j<12\), because increasing
\(j\) by twelve changes \(G_g^{-1}B\) by left multiplication by
\(G_g^{-1}Q_{12}G_g\) and right multiplication by \(Q_{12}^{-1}\).
These are both actual stabilizer matrices by step 2, the first
scaling \(u'\), the second inversely scaling \(u\). The whole
matrix \(B\) changes by braid conjugation.

### Zero pairing

For \(f_0\ne0\) introduce \(s=j+L\). The two parameters separate
exactly.
\[
 S=\begin{pmatrix}y^{j-s}A&y^{-s} B_0\\y^j C_0&D\end{pmatrix}
  =\begin{pmatrix}y^{-s}&0\\0&1\end{pmatrix}
   \begin{pmatrix}A&B_0\\C_0&D\end{pmatrix}
   \begin{pmatrix}y^j&0\\0&1\end{pmatrix}.                     \tag{3}
\]
All four constants are nonzero. The diagonal entries are
proportional to \(-(-t)^w T^*\) and \(T\), respectively.
The difference of column degrees differs from \(j\) by a quantity
between \(\deg A-\deg B_0\) and \(\deg C_0-\deg D\), regardless
of \(s\). The inverse gives the same conclusion for \(s\) independently
of \(j\). Apply (2) at each end. At an end admitting scalings use
residues modulo twelve for that parameter, as follows.

* Increasing \(j\) by twelve with \(s\) fixed decreases \(L\) by
  twelve. Multiply \(G_g^{-1} B\) on the right by the stabilizer
  scaling \(v\) by \(y^{12}\) and \(x\) by \(y^{-12}\), fixing \(u\).
  The \(x\) scaling is supplied by \(a^{-12}\). The normalized
  matrix changes by conjugation by \(Q_{12}\).
* Increasing \(s\) by twelve with \(j\) fixed increases \(L\) by
  twelve. Multiply \(G_g^{-1} B\) on the left by the stabilizer
  scaling \(v'\) by \(y^{-12}\) and \(x\) by \(y^{12}\), fixing \(u'\).
  The normalized matrix is unchanged.

For \(f_0=0\) the matrix in (3) is just
\(\operatorname{diag}(y^{-L} A,D)\) with \(A D\ne0\).
The inverse degree difference bounds \(L\) if the output losses
are bounded. Otherwise the second scaling above reduces \(L\)
modulo twelve.

### Why these residue reductions preserve existence

Every such step and its inverse are fixed left and right multiplications
in the stabilizer after removing \(g\). Consequently an actual
solution yields another actual braid at the next parameter with the
same prescribed placement. Their matrices are braid-conjugate,
so they have the same writhe and permutation cycle type, and conjugate
folds. Indeed the matrix kernel lies in the
[kernel of folding](four-strand-half-twist-fold.md#converse-at-the-group-level).
Thus the unit Jones condition is preserved.

The stabilizer exponent \(M\) cannot change in such a step on an
actual solution. It is an additive integer on the stabilizer,
well-defined by the factorization \(Z^M a^{w(D)-6M}\) of the fold
of a stabilizer element \(D\). Each step would change it by a fixed
amount, and iterating would contradict its finite range at this
placement unless the change is zero. This also explains the use
of exact scalings instead of merely projective ones.

The finite intervals and residue sets now give a finite list of
matrices on which to use step 1. This proves termination and
coverage.

## Checks of the disk steps

Run

~~~sh
python3 scripts/four-strand-disk-descent.py
~~~

The script checks both pairs of exceptional eigenlines after a
nontrivial translate, computes degree loss bounds for the four
vectors in the shared-crossing proof, and recovers all 23 of its
exponent lists from matrices computed independently by the
three-dimensional word action. No word search is used in recovery.
