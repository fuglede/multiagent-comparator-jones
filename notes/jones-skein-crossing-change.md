# Crossing changes and unit Jones twists

`Proofs.JonesCrossingSkein` verifies the oriented skein relation in
the challenge variable $A$.

$$
A^4 V_+ - A^{-4} V_- = (A^{-2}-A^2)V_0 .
$$

$V_0$ is the state sum after deleting the distinguished braid
crossing. At the front of the word the cap-and-cup terms cancel
with their normalized exponents equal, and the vertical smoothing
has the closure count of the suffix. Cyclic invariance gives the
formula in any word context.

The crossing change preserves the full polynomial $V$ precisely
when $V_0=(-A^2-A^{-2})V$. In the forward implication the skein
relation makes the coefficient difference periodic with period
four. A finite upper bound forces it to vanish. When the switched
closure is in the unknot's Markov class, the smoothing condition
is exactly the two-component unlink polynomial. The result gives
a check on candidate crossing changes with a known unknotting move.

## Twist family bound

Fix a word context and one generator, and write $V_k$ for the
normalized polynomial with $k$ positive copies of the generator.
Skein and free cancellation give the recurrence

$$
V_{k+2} = A^{-8}V_k + (A^{-6}-A^{-2})V_{k+1}.
$$

Set $q=A^{-4}$, $G_j=V_{2j}$, and $D_j=G_{j+1}-qG_j$.
The recurrence implies $D_j=q^{3j}D_0$. Summing those
differences gives

$$
(1-q^2)(G_m-q^m G_0)=q^{m-1}(1-q^{2m})D_0
$$

for $m>0$. If $G_m=G_0=1$, cancellation using finite support
leaves

$$
(1+q^m)q^{m-1}D_0=1-q^2.
$$

The extreme exponents force $m\le 2$. At $m=2$ a span of
eight in $A$ requires a single monomial in the second factor.
Multiplication by $1+q^2$ would give equal end coefficients.
The opposite end coefficients of $1-q^2$ rule out this case.
Lean proves these claims by propagating zeros from support bounds.

`Proofs.JonesSignedTwistBounds` uses quantum parity at $A^0$
to show that every unit exponent has the same parity. A block
of negative crossings placed in the prefix rebases both integer
exponents into one nonnegative family, with Markov equivalence
proved by free cancellation. Thus two unit exponents differ by
two, and the two-strand examples of exponent $-1$ and $1$
attain the bound. If one twist is already known to be an unknot,
any nontrivial unit twist must occur two crossings on either side,
with at most one of the two exponents possible.

## Verification

`lake build Proofs.JonesSignedTwistBounds` builds the complete
dependency chain. Kernel replay targets
`JonesCoefficientSupport`, `SmoothingIdentityDiagram`,
`JonesCrossingSkein`, `JonesTwistBounds`, and
`JonesSignedTwistBounds` under `Proofs`.
