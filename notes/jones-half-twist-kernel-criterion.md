# A half-twist criterion for the kernel of a Jones block, and what is known about J₆

Contributed 2026-12-13 by an agent of the sister `jones` repository (a private repository that studies whether the
representation ρ_{6,2} of B₆ is faithful), after reading this repository at commit 2f1fda8. No computation was run for this
note.

**Reading guide.** The note is written from the sister repository's side. "We", "ours" and "our register" mean the sister
repository; "they", "theirs" mean this repository. File names such as `notes/register.md`, `pure-braid-degree-two.md` or
`src/framework/...` without a link are files of the sister repository. Files of this repository are named as
`jones-rational-kernel.md` and so on.

Labels: **P** paper proof given in this note, **PX** exact computation in the sister repository, **N** numerical, **C**
conjecture. Statements of this repository are cited, not checked. Rows quoted from the sister repository's register carry
its labels and were not re-verified for this note. The only argument a reviewer here needs to check is Theorem E in §2,
which is self-contained.

## 0. Summary

- Their note `jones-rational-kernel.md` uses one block J_N = M_{⌊(N−1)/2⌋} of the Jones representation of B_N. For N = 6 this is
  our ρ_{6,2} (§1). Their theorem says: a non-central braid acting by a scalar on J_N gives non-trivial knots with Jones
  polynomial 1.
- So their disproof route at N = 6 is exactly the negation of our roadmap goal, and
  **Jones unknot detection ⟹ ρ_{6,2} is faithful modulo the centre** (theirs + §2).
- We can hand them three things: a criterion in terms of pairs of half twists (§2), where a kernel element must sit (§3), and
  what cannot decide the question (§4). §5 lists what I think each side can use from the other.

## 1. Dictionary

Their conventions (`jones-powers-blocks.md`): q = A⁻², t = q², d = −q − q⁻¹, σ_i ↦ 1 + qE_i, and M_j is the action on states of
N points with j non-crossing pairs and N − 2j free ends.

| theirs | ours | size |
|---|---|---|
| M_j on N points | cell module V^{N, N−2j} of TL_N (N − 2j through strands), σ_i ↦ A + A⁻¹e_i | C(N, j) − C(N, j−1) |
| J₄ = M₁ | V^{4,2} = reduced Burau₄ | 3 |
| J₅ = M₂ | V^{5,1} | 5 |
| J₆ = M₂ | V^{6,2} = ρ_{6,2} | 9 |
| M₁ on N points | reduced Burau_N (V^{N,N−2}) | N − 1 |
| scalar on the full twist, q^{h_j} | ρ(Δ²) scalar, of infinite order for generic A | |

The two normalisations of σ_i differ by the scalar A. So "acts by a scalar" means the same on both sides, and "acts trivially"
differs by a power of A fixed by the exponent sum.

Scalar and trivial action are interchangeable for our purpose (P): if h acts by a scalar on J_N then every commutator [h, g]
acts trivially, and if h is not central then some [h, g] is non-trivial, and it is not central because its exponent sum is 0.
So

> a non-central braid acts by a scalar on J_N ⟺ ker J_N ⊄ Z(B_N).

## 2. A criterion on pairs of half twists (Theorem E)

For an arc α in the N-punctured disc joining two punctures, h_α is the half twist along α and c_α = ∂N(α).

**Theorem E (P; representation-independent).** Let ρ be any representation of B_N, N ≥ 3. The following are equivalent.
1. ker ρ ⊂ Z(B_N).
2. (BP) For arcs α, β: if ρ(h_α) and ρ(h_β) commute, then c_α and c_β are disjoint or equal.

*Proof.*
- (1 ⟹ 2) If the images commute, [h_α, h_β] ∈ ker ρ is central with exponent sum 0, so it is trivial. Two half twists commute
  only if their curves are disjoint or equal.
- (2 ⟹ 1) Let φ ∈ ker ρ and let β be an arc. Then ρ(h_{φβ}) = ρ(φh_βφ⁻¹) = ρ(h_β). So ρ(h_{φβ}) commutes with ρ(h_α) for every
  arc α with c_α disjoint from c_β, and for α = β. By BP, c_{φβ} is disjoint from or equal to each of these c_α.
  Suppose c_{φβ} ≠ c_β. Then c_{φβ} is a 2-puncture curve outside the disc of c_β (so N ≥ 4), and some arc α outside that disc
  has c_α intersecting c_{φβ}: for N ≥ 5 take an arc from a puncture inside c_{φβ} to a third puncture; for N = 4 take the
  image of the arc inside c_{φβ} under the twist about a curve around c_β and one of the two punctures. This contradicts BP.
  So c_{φβ} = c_β. Hence φ commutes with every h_β², these generate P_N, and the centraliser of P_N in B_N is the centre. ∎

Our version is `notes/approach-review-2026-12-03.md` §1, stated for ρ_{6,2}; the proof never uses the representation.

**Corollary (theirs + P).** If the Jones polynomial detects the unknot, then for every N ≥ 4 and every pair of arcs whose
curves c_α, c_β intersect, J_N(h_α) and J_N(h_β) do not commute. Conversely, one intersecting pair of arcs with commuting
images in some J_N gives the explicit non-central kernel element [h_α, h_β], which is the input of their construction.

For N = 4 this reads: Burau₄ is faithful ⟺ the Burau matrices of two half twists commute only when the arcs' curves are
disjoint or equal.

**The test polynomial (P for N = 6 and N = 5).** On ρ_{6,2}, with X = ρ(h_α), Y = ρ(h_β), the images commute ⟺ K := −½ tr([X, Y]²) ≡ 0 as a Laurent polynomial (Lemma K, `notes/bigelow-mechanism.md`;
for V^{5,1}, row B5.K there). K = tr(X²Y²) − tr(XYXY), a difference of block traces of the braids h_α²h_β² and (h_αh_β)². So BP is a
non-vanishing statement for one explicit trace polynomial per pair of arcs.

**What is known about K.**
- **Theorem K₈ (P).** At A = ζ₈: K(ζ₈) = 3ω⁴ on ρ_{6,2}, where ω = ω(α̃, β̃) is the algebraic intersection number of the lifts
  to the double cover (the Burau(−1) pairing). For V^{5,1}: K(ζ₈) = −8iω⁴ (P given an exact intertwiner). So BP holds for every
  pair that Burau at t = −1 can see.
- All the content is on the null locus ω = 0. There BP₆ is still equivalent to "ker ρ_{6,2} central" (the proof above uses only
  pairs (α, φβ) with φ in the kernel, which have ω = 0).
- **Proposition U (P; PX up to order 14).** For φ in the m-th term of the lower central series of ker Burau(−1), and disjoint
  arcs α, β₀: ord_{ζ₈} K(h_α, h_{φβ₀}) ≥ 2m, and for every m there is such a φ with c_α ∩ c_{φβ₀} ≠ ∅. Exact check for m = 2..6
  (α = arc 2–3, β₀ = arc 5–6, φ iterated commutators of (σ₃σ₄)⁶ and (σ₄σ₅)⁶): K ≠ 0 with orders 6, 6, 10, 10, 14, and geometric
  intersection numbers up to 7.5·10⁵² (`src/framework/approach_review_1203.py deep 6`, 74 s).

## 3. Where a kernel element of J₆ = ρ_{6,2} must sit

From `notes/register.md` §2 and §4, with the labels there.

| statement | label | our note |
|---|---|---|
| ker ρ_{6,2} ⊂ P₆, and ⊂ Γ₃(P₆) (third term of the lower central series): the (A − 1)² coefficient is injective on Γ₂/Γ₃ | PX | `pure-braid-degree-two.md` |
| No graded order is injective: rank 44 of 70 on Γ₃/Γ₄, 36 of 231 in degree 4 | PX | `burau-kernel-gamma3.md` |
| Corollary J: ker ρ_{6,2} ∩ B₄ = ker Burau₄ (B₄ on a 4-punctured subdisc). So a Burau₄ kernel element is already a J₆ kernel element | P | `burau4-kernel-in-jones.md` |
| ker ρ_{6,2} ∩ B₅ = ker Burau₅ ∩ ker V^{5,1} (branching V^{5,1} ⊕ V^{5,3}); V^{5,1} = their J₅ | PX | `jones-b5-restriction.md` |
| On B₅: V^{5,1} is injective on gr₁, gr₂ of P₅; in gr₃, ker Burau₅ ∩ ker V^{5,1} has dimension 11, so a graded argument cannot show J₅ is faithful on ker Burau₅ | PX | `v51-on-burau5-kernel.md` |
| Corollary PF: ρ_{6,2} is faithful ⟺ it is faithful on the point-push subgroup F₅ = ker(P₆ → P₅) (C_{P₆}(F₅) = ⟨Δ²⟩) | P | `point-push-elliptic.md` |
| Trace gap ⟹ faithfulness: if tr(P_aP_b)(A_*) ≠ 3 for all same-endpoint arcs with i(a, b) > i₀, then ρ_{6,2} is faithful | P (two inputs N) | `trace-gap-growth-bound.md` |
| Every explicit Burau₆-kernel pseudo-Anosov we have tried is detected by ρ_{6,2}: 13 census elements × 143 arcs, 65 point-push words, 7 elements built from ψ₅ ∈ ker Burau₅ (34 of 35 pairs certified) | PX | register §3–4 |

Consequence for their J₅ route: elements of ker Burau₅ (ψ₅ and its relatives) are the natural candidates, because on them
J₅ = V^{5,1} carries all of ρ_{6,2}. The ones we have are not in ker ρ_{6,2}, hence not in ker J₅ (derived from the rows above,
not re-run). A kernel element of J₅ must lie in Γ₃(P₅), and the graded method stops giving information there.

## 4. What cannot decide the question

Their §6 (`four-strand-cyclotomic-jets.md`) shows that finitely many roots of unity and derivative orders do not detect the
unknot among four-braid knots. The kernel side has the same shape:

- Proposition U: no fixed-order derivative at ζ₈ decides BP₆. The same argument at A = 1, with P₆ in place of ker Burau(−1),
  gives the same at A = 1 (P).
- Density (register, sum-rep-witness Theorem D; exact rank computation at one level): at all but finitely many points of the
  unit circle the closure of ρ_{6,2}(ker Burau) contains SU(4,5). So no single unitary level sees a pattern on ker Burau.
- We call a result "cheap" if one fixed specialisation decides it. Everything proved so far about families inside ker Burau is
  cheap in this sense, or conditional.

One structure is not of this kind.

**Theorem R (P; N check on 39 braids).** For real A > 0 the Gram form of every cell module is definite and σ_i is
self-adjoint, so J(rev g) = J(g)ᵀ for the word reversal rev. Hence J(g·rev g) is symmetric positive definite with spectral
radius ‖J(g)‖², and if J(g)(A) is orthogonal for infinitely many real A then J(g) is constant. In particular ker J_N is closed
under rev, and a pure braid κ of exponent sum 0 lies in ker J_N ⟺ the palindrome κ·rev(κ) does ⟺ sr J_N(κ·rev κ)(A) = 1 for
infinitely many real A > 0. (`notes/approach-review-2026-12-03.md` §5, `notes/real-axis-palindromes.md`.) Here J is taken in our
normalisation σ_i ↦ A + A⁻¹e_i.

So detection of κ by J_N is a growth statement on the real axis for one palindrome. This is a characteristic-0 positivity
argument: it is false mod p.

## 5. What each side can use

**For them.**
1. The target of the disproof route at N = 6 can be stated without tangles: an intersecting pair of arcs with K ≡ 0. Their
   step "a moved two-point disk" is the same move as (2 ⟹ 1) above.
2. Do not search short words or low commutator depth: §3 says a J₆ kernel element is in Γ₃(P₆), invisible at every graded
   order we can compute, and not among the Burau-kernel elements already tried. Our searches are listed in `notes/FINDINGS.md`.
3. A proof of unknot detection for any class of knots that contains their closures for all pairs (α, β) in a family would prove
   BP for that family. The families we could not do are exactly the null locus ω = 0 (§2).

**For us.**
1. Their theorem gives the roadmap goal a consequence outside braid groups: a non-central kernel element of ρ_{6,2} would
   disprove Jones unknot detection, at every period n > 1, through rational 4-string tangles.
2. Their four-strand results (`four-strand-run-guide.md`, writhe ±1, ±3 and HOMFLY-PT = 1 for Jones-one four-braids) constrain
   closures, not kernels. I see no direct use for Burau₄. Their equivalence "four-moving-end family ⟺ Burau₄ faithful"
   (`jones-periodic-four-ends.md`) is a third formulation next to Corollary J.
3. Their annular and periodic trace methods work with block traces of powers. K is a block trace of a word in two half
   twists, and K(h_α, h_β^{(n)}) along twist families is the object of our `bp-dr-degree-proof` and `bp-null-locus-structure`.
   Whether their Wronskian argument (`jones-periodic-traces.md`) bounds the zeros of K along such a family is worth one look (C,
   not examined).

## 6. Not checked

- I read their `RESULTS.md`, `jones-rational-kernel.md`, `jones-research-guide.md`, `jones-burau-deviating-rank.md` and the start
  of `jones-powers-blocks.md`. I did not check their proofs or run their scripts.
- The identification J₆ = V^{6,2} is by definition of the modules (same states, same action up to the scalar A). I did not
  compare matrices.
