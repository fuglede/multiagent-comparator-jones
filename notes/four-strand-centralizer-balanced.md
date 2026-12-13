# Opposite outer powers and the centralizer itself

Continue with the notation and formulas of the
[half-twist centralizer theorem](four-strand-centralizer.md).

**Theorem (paper proof).** In (1), unit Jones detects the unknot
also when \(h+k=0\) or \(hk<0\). Combined with the preceding
theorem the only outstanding outside powers, up to exchange
and inversion, are \((h,k)=(1,0)\).

## Small and large ranges without a formula for the folded span

Write \(I_w=[(w-3)/2,(w+3)/2]\). For any unit-Jones four-braid
knot the standard trace \(T\) either has all its degrees in \(I_w\),
or its extreme degrees add to \(w\) and their coefficients are
equal. Indeed \(U=y^w U(1/y)\) by the folded determinant and
unitarity, while \(s+1\) in (6) is reciprocal with degrees
\(-1,0,1\). The right side in (6) is supported on \(I_w\)
enlarged by one place at each end. A term outside this enlarged
range must be matched by its reflection in \(w/2\), including
its coefficient. This proves the alternatives. We will not
need the leading coefficient to be a unit here.

## Opposite signs

By the preceding theorem suppose \(p=0,1,-1\). Take \(h>0>k\).
First suppose the internal list contains both signs. The \(y^{S+R}\)
in (4) is strictly interior to the range (8), and only the
\(M_{11}\) term multiplied by an outside power can contribute at
either extreme. Thus the span is \(A+h-k\ge4\), but (8) gives
**opposite signs** at the two ends. This contradicts both
alternatives.

By inversion and exchange take a nonempty one-sign list to be
positive. Its lowest degree in \(T\) is \(R+k\), with coefficient
\(-\eta\), where \(\eta=(-1)^{e+r}\). Its highest is
\(R+A+h-\delta\) for some \(\delta\ge0\). If \(\delta=0\)
the high coefficient has to be positive and \(\eta=1\), since
(9) otherwise cancels against \(y^{S+R}\). Thus the signs differ.
If the degrees are not contained in \(I_w\), we must therefore
have \(\delta\ge1\). Equating the sum of degrees to \(w\)
requires
\[
                        R=-A-\delta,\qquad w=p-A-3\delta .
\]
The bound \(w\ge-3\) forces \(p=1,A=1,\delta=1\).
Then \(r=2,\ R=-2,\ e=-2\), giving \(\eta=1\) and no cancellation,
a contradiction.

If all degrees lie in \(I_w\), then \(R+k\ge(w-3)/2\) gives
\(R\le3-2A+k-h\). Using \(w=2A+3R+p\ge-3\) yields
\[
                         4A+3(h-k)\le12+p .
\]
Since \(h-k\ge2,\ p\le1\), we have \(A=1,\ r=2\).
Odd writhe forces \(p\) odd, so \(h-k\ge3\), giving again
\(p=1,\ h=2,\ k=-1,\ R=-2\). With \(\eta=1\) the span is
\(A+h-k=4\), impossible.

For an empty internal list, odd writhe gives \(p=0\) and
\(w=3R=\pm3\). Take \(R=1\) by inversion, hence \(X=K\).
The folded trace is zero by (3), and (6) requires \(T=y\).
The empty-list formula in the preceding proof now gives
\(y^h+y^{-h}=2\), impossible for \(h>0\).

## No outside powers

Assume \(\beta=X\) commutes with the half twist.
There is an eigenvalue \(y^N\) on the line \(\xi\), where
\(N=S+R\). Write \(M\) for the action on the complementary plane.
The [four-strand determinant identity](four-strand-unitary-obstruction.md#consequences-and-verification-boundary)
and the [improved writhe bound](four-strand-fifth-axis.md) imply
\[
    (1-y^N)\det(I-M)=(1-y)(1+y^2)(-y)^{(w-3)/2}.
\]
The plane has Laurent matrices in the original plane basis,
so \(N=\pm1\). Indeed \(N=0\) is impossible, every even \(N\)
would give a root at \(-1\), and every odd \(|N|>1\) would
give a nontrivial odd-order root. Invert so that \(N=1\).
Then \(R=w-2,\ S=3-w\), and
\[
        \operatorname{tr}M
            =1+y^{w-1}-(1+y^2)(-y)^{(w-3)/2}.                       \tag{1}
\]

Now reduce the word **cyclically within the centralizer**.
Move any outside \(L\)-powers together by cycling and replace
each newly adjacent \(K K\) by \(\Delta\), stopping if one
\(K\) remains. As \(R\) is odd there is always at least one.
The result is \(\Delta^e K\) or
\(\Delta^e K L^{n_1}\cdots K L^{n_r}\) with every \(n_i\ne0\).
Here \(S,A\) are the signed and unsigned sums of this cyclic
list, and \(r\) still counts the \(K\)'s. The relations for
\(w,N,R,S\) continue to hold by the same generator actions.

For a nonempty cyclic list the trace of \(M\) is nonzero and
has span \(A\). Use the same preferred path argument as in
(8), now around the circle. Every power is nonzero, and the
normalized switch product has nonzero constant term at each
end, so both extrema survive.
For \(w=3,-1\) the right side of (1) vanishes. For \(w=-3\)
it has span four whereas \(A\ge S=6\). Thus a nonempty cyclic
list needs \(w=1\), where the span is two and \(S=2\).
The only possibility since \(r\) is odd is \(r=1,n_1=2\).
This gives \(\Delta^{-1}K L^2=b^{-1}L\).
The empty cyclic list has \(N=1\) only for \(e=0\), giving
\(K=Lb\). Both words destabilize to the unknot.
