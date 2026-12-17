import ArborescentTopology.ProjectionZero

/-!
# The region between two height graphs carrying the two parts of a knot
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}

/-- Each vertical interval either collapses or has unbranched interior.
The two faces carry the overpasses and underpasses respectively. -/
structure Layer (K : Set RoundThree) where
  run : I × Boundary → RoundThree
  cont : Continuous run
  same : ∀ {s t : I} {x y : Boundary}, run (s,x) = run (t,y) →
    x = y ∧ (s = t ∨ ∀ a b, run (a,x) = run (b,x))
  clear : ∀ {t : I} {x : Boundary}, run (t,x) ∈ K →
    t = 0 ∨ t = 1 ∨ ∀ a b, run (a,x) = run (b,x)
  meets : ∃ x, run (0,x) = run (1,x) ∧ run (0,x) ∈ K
  connected : IsConnected K
  covers : ∀ y ∈ K, ∃ t x, run (t,x) = y

namespace Layer

variable (L : Layer K) (h : BranchMap r τ K)

/-- The double over the middle graph of the layer. -/
def Mid (r : W → RoundThree) := {y : Boundary × W | r y.2 = L.run (half,y.1)}

theorem mid_compact [CompactSpace W] (h : BranchMap r τ K) : CompactSpace (L.Mid r) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (h.quotient.continuous.comp continuous_snd)
    (L.cont.comp (continuous_const.prodMk continuous_fst))).isCompact

def partner (u : L.Mid r) : L.Mid r :=
  ⟨(u.val.1,τ u.val.2),(h.over _).trans u.prop⟩

theorem partner_cont : Continuous (L.partner h) :=
  (continuous_subtype_val.fst.prodMk (h.continuous.comp continuous_subtype_val.snd)).subtype_mk _

theorem partner_twice (u : L.Mid r) : L.partner h (L.partner h u) = u :=
  Subtype.ext (Prod.ext rfl (h.invol _))

def toward (s t : I) : I :=
  ⟨(1-(s:ℝ))/2 + s*t,by constructor <;> nlinarith [s.prop.1,s.prop.2,t.prop.1,t.prop.2]⟩

theorem toward_start (t : I) : toward 0 t = half :=
  Subtype.ext (by simp [toward,half])

theorem toward_end (t : I) : toward 1 t = t := Subtype.ext (by simp [toward])

theorem toward_mid (s : I) : toward s half = half := Subtype.ext (by simp [toward,half];ring)

theorem toward_cont : Continuous (fun z : I × I => toward z.1 z.2) := by
  apply Continuous.subtype_mk
  fun_prop

theorem toward_away {p : Boundary} {t : I} (a : L.run (t,p) ∉ K) (s : I) :
    L.run (toward s t,p) ∉ K := by
  intro b
  rcases (show s ≤ (1:I) from s.prop.2).eq_or_lt with rfl|u
  · rw [toward_end] at b
    exact a b
  have v : (s:ℝ) < 1 := u
  have l : 0 < (toward s t:ℝ) := by
    change 0 < (1-(s:ℝ))/2 + s*t
    nlinarith [s.prop.1,t.prop.1]
  have o : (toward s t:ℝ) < 1 := by
    change (1-(s:ℝ))/2 + s*t < 1
    nlinarith [s.prop.1,t.prop.2]
  rcases L.clear b with e|e|e
  · rw [e] at l;exact (lt_irrefl (0:ℝ)) l
  · rw [e] at o;exact (lt_irrefl (1:ℝ)) o
  exact a ((e _ t) ▸ b)

end Layer

end Jones.Arborescent.Pillow.Geometry.Comparison
