import ArborescentTopology.TrailRise

/-!
# Local two-sided motion on the parameter circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

open Bend Flatten

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {o : Fin n → Bool}

variable {q : Angle}

open Sampling Sampling.Cabling Sampling.Cabling.Collar

def Active (F : Angle → Space) (q : Angle) :=
  ∃ v w : Plane, Common v w ∧ ∀ᶠ h : ℝ in 𝓝 0,
    front F (q + phase h) = front F q + h • (if h < 0 then v else w)

theorem Corner.active (h : Corner (trace F) t) : Active F (phase t) := by
  obtain ⟨v,w,a,b,c⟩ := h
  refine ⟨v,w,c,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp a,eventually_nhdsWithin_iff.mp b] with u j l
  rcases lt_trichotomy u 0 with k|rfl|k
  · rw [ite_eq_left k]
    exact j k
  · simp [show phase 0 = 0 from rfl]
  rw [ite_eq_right k.not_gt]
  exact l k

theorem linear_active (h : LinearAt F q v) (k : v.1 + v.2 ≠ 0) : Active F q :=
  ⟨v,v,Common.of_dot (dot_self k),by simpa only [ite_self,front,LinearAt] using h⟩

theorem Active.transfer (h : Active F q) (e : Unchanged F G q) : Active G q := by
  obtain ⟨v,w,c,d⟩ := h
  refine ⟨v,w,c,?_⟩
  filter_upwards [d,e] with u j k
  unfold front at *
  rw [k,e.at_center,j]

theorem Active.speed (h : Active F q) :
    Fast (Prod.fst ∘ front F) q ∨ Fast (Prod.snd ∘ front F) q := by
  obtain ⟨v,w,c,d⟩ := h
  rcases c with a|a
  · left
    apply Rate.fast _ a
    filter_upwards [d] with t k
    simp only [Function.comp_apply,k,rate]
    split <;> simp
  right
  apply Rate.fast _ a
  filter_upwards [d] with t k
  simp only [Function.comp_apply,k,rate]
  split <;> simp

theorem Edge.regular (p : Edge F m o a b v w) :
    ∃ G, Marked G m o ∧ Ambient (knot F) (knot G) ∧
      (∀ q ∈ phase '' Icc a b, Active G q) ∧ ∀ q ∉ phase '' Icc a b, Unchanged F G q := by
  obtain ⟨G,h,k,c,d⟩ := p.improve
  exact ⟨G,h,k,by rintro _ ⟨t,l,rfl⟩;exact (c _ l).active,d⟩

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
