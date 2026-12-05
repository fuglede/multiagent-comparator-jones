# Jones detection on three strands via the Burau trace

Task: [three-strand-burau-trace](../tasks/three-strand-burau-trace.md) (an alternative route to [three-strand-detection](../tasks/three-strand-detection.md), which reduces via Stoimenow and Xu). Check script: [scripts/three-strand-check.py](../scripts/three-strand-check.py).

Labels: **paper proof** (with exact citations of the two imported theorems), **numerical** (exact integer arithmetic,
reported runs). Nothing here is Lean-verified yet.

## Result

**Theorem (paper proof, two imported theorems).** Let `b : Braid` have `b.gaps = 2` (three strands). If
`jonesCoefficient b = oneCoefficient`, then `b` is conjugate in B₃ to one of

    σ₁σ₂⁻¹,   σ₁⁻¹σ₂⁻¹,   σ₁σ₂,

and each of these is `MarkovEquivalent` to `unknot` by explicit moves (§5). So `IsUnknot b`.

The `IsKnot` hypothesis is not needed: polynomial 1 alone forces the three normal forms. The theorem holds for every
word, of every length.

The two imported results:
- **Jones' 3-braid formula (J).** This is Jones, *Hecke algebra representations…*, Ann. Math. 1987, §8.1, (8.2)–(8.4), in
  `background/papers/jones-hecke/paper.txt` lines 1134–1170. It is also Birman, *On the Jones polynomial of closed 3-braids*,
  Invent. Math. 81 (1985). §2 gives a short TL₃ proof, and the formula is checked exactly in the challenge's own conventions.
- **Murasugi's classification of conjugacy classes in B₃.** This is K. Murasugi, *On closed 3-braids*, Mem. AMS 151 (1974),
  in the form stated as Theorem 2.2 of J. Baldwin, arXiv:0804.3624. It is not in the local library.

## 1. Conventions

- **Generators.** `Crossing` index `i` (0-based) with sign `s` is σ_{i+1}^s, so a 3-strand word is a word in σ₁^{±1}, σ₂^{±1}.
- **Variables.** `jonesCoefficient b e` is the coefficient of `A^e` in the writhe-normalised bracket, which is V(t) at
  t = A⁻⁴. So `t^k` corresponds to `A^(−4k)`, and V = 1 means exactly `jonesCoefficient b = oneCoefficient`.
- **Reduced Burau.**

      σ₁ ↦ [[−t, 1], [0, 1]],    σ₂ ↦ [[1, 0], [t, −t]],
      σ₁⁻¹ ↦ [[−t⁻¹, t⁻¹], [0, 1]],    σ₂⁻¹ ↦ [[1, 0], [1, −t⁻¹]].

  Write e for the exponent sum and h = (σ₁σ₂)³ = Δ² (central). A computation gives **Bur(h) = t³·I** (numerical check,
  and immediate from h central with det Bur(σᵢ) = −t).
- **Mirror and orientation.** No mirror convention is needed: formula (J) below is checked in the challenge's exact sign
  convention, and the conclusion is about the word itself.

## 2. Formula (J)

    V(β̂)(t) = (−√t)^e · ( t + t⁻¹ + tr Bur(β) )        for every β ∈ B₃.          (J)

**Numerical check, exact.** The script reimplements `jonesCoefficient` from `Statement.lean`: the same state sum and
component count, with union-find in place of the partition fold. It compares this with (J) on all 87,381 words of length
≤ 8 and on 200 random words of length 9–14. There are 0 mismatches; the run took 496 s.

**Paper proof (sketch).** The Kauffman closure is a trace on the Temperley–Lieb algebra TL₃. Over ℚ(A) this algebra is
semisimple, ≅ ℚ(A) ⊕ M₂(ℚ(A)), so the closure is a linear combination a·χ₁ + b·χ₂ of the two irreducible characters.
- After rescaling each crossing by A^{∓1}, σᵢ has eigenvalues 1 and −t in the 2-dimensional irreducible, and that
  representation is reduced Burau. The 1-dimensional one (eᵢ ↦ 0) sends every σᵢ to 1.
- So (−√t)^{−e}V(β̂) = a + b·tr Bur(β). The values β = 1 (V = t + 2 + t⁻¹) and β = σ₁ (V = −t^{1/2} − t^{−1/2}) give
  b = 1 and a = t + t⁻¹.

This is the knot case of Jones (8.4), written as a single trace identity.

## 3. Reduction to a trace equation

Take β with V(β̂) = 1.
- (J) gives V ∈ (√t)^e·ℤ[t^{±1}]. So **e is even**, e = 2k.
- The condition becomes

      tr Bur(β) = t^{−k} − t − t⁻¹.                                               (T)

- The right side R_k is never 0. It is −t⁻¹ if k = −1 and −t if k = 1. Otherwise it has exactly three terms t^{−k}, −t, −t⁻¹,
  for k = 0 as well.

## 4. Murasugi's families

Murasugi (Baldwin Thm 2.2): up to conjugation β is one of
1. h^d·σ₁σ₂^{−a₁}⋯σ₁σ₂^{−aₙ}, with aᵢ ≥ 0 and some aⱼ ≠ 0;
2. h^d·σ₂^m, with m ∈ ℤ;
3. h^d·σ₁^mσ₂⁻¹, with m ∈ {−1, −2, −3}.

Conjugation preserves the trace and the closure. Write tr Bur(β) = t^{3d}·tr Bur(w), where w is the word after h^d, and
e = 6d + e(w).

### Family 2

tr Bur(σ₂^m) = 1 + (−t)^m for m ≠ 0, and 2 for m = 0.
- For m ≠ 0 the left side of (T) has exactly two terms, both with coefficient ±1. For m = 0 it is 2t^{3d}.
- R_k has one term with coefficient −1, or three terms.
- So (T) never holds.

### Family 3

The traces are tr Bur(σ₁⁻¹σ₂⁻¹) = −t⁻¹, tr Bur(σ₁⁻²σ₂⁻¹) = 0 and tr Bur(σ₁⁻³σ₂⁻¹) = −t⁻² (numerical check, and two-line
hand computations).
- **m = −2.** e = 6d − 3 is odd. Excluded.
- **m = −1.** k = 3d − 1, so (T) reads −t^{3d−1} = R_{3d−1}.
  - A single term on the right needs 3d − 1 = ±1, so d = 0, which gives −t⁻¹ = R_{−1}. ✓
  - **Survivor: σ₁⁻¹σ₂⁻¹.**
- **m = −3.** k = 3d − 2, so (T) reads −t^{3d−2} = R_{3d−2}. This needs 3d − 2 = ±1, so d = 1, which gives −t = R₁. ✓
  - **Survivor: hσ₁⁻³σ₂⁻¹**, which is conjugate to σ₁σ₂:
    - σ₂⁻¹σ₁⁻¹σ₂⁻¹ = σ₁⁻¹σ₂⁻¹σ₁⁻¹, so (σ₁σ₂)⁻² = σ₁⁻¹σ₂⁻¹σ₁⁻², a cyclic permutation of σ₁⁻³σ₂⁻¹;
    - h is central;
    - so hσ₁⁻³σ₂⁻¹ ~ h(σ₁σ₂)⁻² = σ₁σ₂.

### Family 1

The argument evaluates at t = −1.
- **The matrices at t = −1.** σ₁ ↦ U = [[1,1],[0,1]] and σ₂⁻¹ ↦ L = [[1,0],[1,1]], so L^a = [[1,0],[a,1]] and
  Bur(h) ↦ −I.
- **Evaluating (T).** The left side becomes (−1)^d·T with T = tr(UL^{a₁}⋯UL^{aₙ}). The right side becomes
  R_k(−1) = (−1)^k + 2 ∈ {1, 3}.
- **Lemma (paper proof).** T ≥ 2 + n·aⱼ for every j.
  - All matrices involved are non-negative, and the trace of a product of non-negative matrices is monotone in each
    factor.
  - Replace L^{aᵢ} by I ≤ L^{aᵢ} for i ≠ j, and cycle. This gives T ≥ tr(Uⁿ L^{aⱼ}) = tr [[1 + n·aⱼ, n], [aⱼ, 1]] = 2 + n·aⱼ.
- **Consequences.**
  - Some aⱼ ≥ 1, so T ≥ 3.
  - (T) at t = −1 then forces T = 3, d even and k even.
  - T = 3 forces n·aⱼ ≤ 1 for all j, so n = 1 and a₁ = 1: w = σ₁σ₂⁻¹.
  - The script confirms the lemma for n ≤ 4 and aᵢ ≤ 3.
- **The full equation.** Now tr Bur(w) = −t + 1 − t⁻¹ and e = 6d, k = 3d. (T) reads t^{3d}(1 − t − t⁻¹) = t^{−3d} − t − t⁻¹.
  - The +1-coefficient terms sit at 3d and −3d, so d = 0.
  - **Survivor: σ₁σ₂⁻¹.**

**Cross-check (numerical).** The script scans Murasugi forms with |d| ≤ 3, |m| ≤ 8 in family 2, and n ≤ 3, aᵢ ≤ 3 in
family 1. Exactly three have V = 1: (3) d = 0, m = −1; (1) d = 0, a = (1); (3) d = 1, m = −3. The script recomputes each
with the state sum directly; each has V = 1 and is a knot.

## 5. Markov reductions of the survivors

**From β to its normal form.** In the challenge, conjugation is realised by Markov moves: u·w·u⁻¹ → (`cycle`) w·u⁻¹·u
→ (`artin`, `cancel`) w. Equality in B₃ is realised by `BraidStep` and its symmetric closure. The positive braid relation
plus free cancellation generate the group relations, and `MarkovEquivalent` is symmetric.

Each survivor, as a word with `gaps = 2`:
- **σ₁σ₂⁻¹** = `[⟨0,+⟩, ⟨1,−⟩]`. This is `stabilize` (sign −) of `⟨1, [⟨0,+⟩]⟩`, which is `stabilize` (sign +) of
  `unknot = ⟨0, []⟩`.
- **σ₁⁻¹σ₂⁻¹.** The same, with signs (−, −).
- **σ₁σ₂.** The same, with signs (+, +).

In each case the last letter is `⟨Fin.last 1, s⟩` applied to a widened word, matching `MarkovStep.stabilize` exactly.
For σ₁σ₂, the word reached from hσ₁⁻³σ₂⁻¹ takes the Artin and cycle moves of §4.

## Status and gaps

| statement | status |
|---|---|
| (J) in the challenge's conventions | numerical (all 87,381 words of length ≤ 8 plus 200 longer, exact); paper proof via TL₃ semisimplicity, as in Jones §8.1 |
| V = 1 ⇒ e even; trace equation (T) | paper proof |
| Families 2 and 3, and family 1 via the t = −1 positivity lemma | paper proof (the case traces are also checked numerically) |
| Murasugi's classification | imported (Murasugi 1974; Baldwin arXiv:0804.3624 Thm 2.2) |
| Survivors are Markov-trivial | paper proof, explicit moves |
| Three-strand detection: V = 1 ⇒ `IsUnknot` for every 3-strand word | **paper proof, conditional only on the two cited theorems** |

**What a Lean proof would need.**
- (J) can be proved in Lean the same way as the two-strand recurrence, by a TL₃ skein recursion on the word. That is
  self-contained.
- Murasugi's classification is the hard import. It is the conjugacy problem in B₃/⟨h⟩ ≅ PSL₂(ℤ), and is provable through
  the Burau image at t = −1 together with the elliptic/parabolic/hyperbolic split of SL₂(ℤ). It is still a sizeable piece
  of formalisation.
- **A possible shortcut.** The proof uses Murasugi only to reduce a word to normal form. An induction that reduces the word
  directly while preserving the trace could avoid the full classification. Two monotone quantities might drive it: the
  positivity of T at t = −1, and the span of tr Bur.
