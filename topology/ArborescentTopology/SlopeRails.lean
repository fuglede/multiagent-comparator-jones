import ArborescentTopology.SlopeOrder

/-!
# Strict travel along the oppositely oriented flat cable strands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

open Bracket.Model.Ribbon

namespace Collar

variable {x y : ℝ} {F : Angle × ℝ → Plane} {g : Angle → ℝ}

open Twists Screen.Bracket

variable {A : Frame} {n : ℕ} {u : Visit n → ℝ} {t : Fin n → Bool}
    {w : Space} {a d : ℝ}

open scoped NNReal

variable {f L : Angle → ℝ} {z : Angle} {δ : ℝ} {K : ℝ≥0} {c : Angle → Plane}

theorem Ordered.signed (p : Ordered f L z s) (b : Bool) :
    ∃ r : ℝ, 0 < r ∧ ∃ a, Travels (fun x => along f L z s (sign (!b)*x)) r a := by
  obtain ⟨r,k,d,l⟩ := p
  cases b
  · exact ⟨r,k,d,by simpa [sign]⟩
  have v {x : ℝ} (h : x ∈ Ioo (-r) r) : -x ∈ Ioo (-r) r :=
    ⟨neg_lt_neg h.2,neg_lt.mp h.1⟩
  refine ⟨r,k,!d,?_⟩
  simp only [Bool.not_true,sign,Bool.false_eq_true,ite_false,neg_one_mul]
  cases d <;> intro i j o q w <;> exact l (v q) (v j) (neg_lt_neg w)

theorem rail_point (w : Source) (r t : ℝ) :
    centered r 0 (shift w t) =
      (origin w + phase (sign (!w.1)*t),(sign w.1*r,0)) := by
  obtain ⟨x,h⟩ := phase_quotient.surjective (origin w)
  rw [on_strand h.symm,strand_shift,strandAt,centered_at,flat_normal _ _ _ _ rfl]
  simp only [strandAt,origin,turnBack_twice]
  rfl

theorem Moving.orders (p : Moving c) (δ : ℝ) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ z, Ordered (Prod.fst ∘ c) (-weight δ (Prod.snd ∘ c)) z s ∨
      Ordered (Prod.snd ∘ c) (weight δ (Prod.fst ∘ c)) z s := by
  apply uniform_test
  intro z
  rcases p z with l|l
  · filter_upwards [l.order (weight_bound (Prod.snd ∘ c) δ).neg] with v h
    exact Or.inl h
  filter_upwards [l.order (weight_bound (Prod.fst ∘ c) δ)] with v h
  exact Or.inr h

theorem Moving.travel (p : Moving c) (δ : ℝ) (g : Angle → ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), LocalOrder (stack (ribbon δ c) g ∘ centered r 0) := by
  have l := (continuous_neg.tendsto (0:ℝ))
  rw [neg_zero] at l
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [p.orders δ,l.eventually (p.orders δ)] with r a b w
  have h : sign w.1*r = r ∨ sign w.1*r = -r := by cases w.1 <;> simp [sign]
  have k := Or.elim h
    (fun e => e.symm ▸ a (origin w)) (fun e => e.symm ▸ b (origin w))
  rcases k with m|m <;> obtain ⟨q,h,i,u⟩ := m.signed w.1 <;> refine ⟨q,h,i,?_⟩
  · left
    unfold alongAxis
    simp only [Function.comp_apply,rail_point]
    exact u
  right
  unfold alongAxis
  simp only [Function.comp_apply,rail_point]
  exact u

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
