import ArborescentTopology.ExitLocal

/-!
# Directed coordinate germs for both planar visits of each crossing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

open Diagram Bracket.Model.Ribbon Sampling Sampling.Cabling Sampling.Cabling.Collar CircuitOrder

variable {F G : Angle → Space} {m : Visit n → Angle} {s : Fin n → Bool}
    {p : Plane} {D : Crossings K n} {e : Angle ≃ₜ K} {P : Projection K n}

def Directed (Q : Plane → Plane) (F : Angle → Space) (z : Angle) (b : Bool) :=
  ∀ᶠ t : ℝ in 𝓝 0, ∃ d : ℝ,
    Q (F (z + phase t)).1 = Sense.line b d ∧ (t ≠ 0 → 0 < t*d)

def ChartsAt (F : Angle → Space) (m : Visit n → Angle) (i : Fin n) :=
  ∃ Q, ExitOrder.Positive Q (F (m (i,false))).1 ∧ ∀ b, Directed Q F (m (i,b)) b

structure Charted (F : Angle → Space) (m : Visit n → Angle) (s : Fin n → Bool) : Prop
    extends Marked F m s where
  axes : ∀ i, ChartsAt F m i

theorem near_ordered {f : I → K} (q : LocalCrossing.Ordered e f) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ v, e (e.symm (f half) + phase t) = f v ∧
      (t ≠ 0 → 0 < t * LocalCrossing.coord v) := by
  obtain ⟨g,b,c,d⟩ := q
  have v := (continuous_const.add continuous_id :
    Continuous (fun t : ℝ => g half+t)).tendsto 0
  simp only [Pi.add_apply,add_zero] at v
  filter_upwards [v (Icc_mem_nhds (c Bracket.half_inside.1) (c Bracket.half_inside.2))]
    with t k
  obtain ⟨y,h⟩ := intermediate_value_univ 0 1 b k
  change g y = g half+t at h
  refine ⟨y,?_,fun a => ?_⟩
  · have l : e.symm (f half) = phase (g half) := by rw [← d,e.symm_apply_apply]
    rw [l,← d y,h]
    rfl
  rcases lt_or_gt_of_ne a with j|j
  · exact mul_pos_of_neg_of_neg j (Sense.coord_side.1.mpr
      (c.lt_iff_lt.mp (by linarith)))
  exact mul_pos j (Sense.coord_side.2.mpr (c.lt_iff_lt.mp (by linarith)))

variable {H : Plane ≃ₜ Plane} {i : Fin n}

def localMap (p : Plane) (H : Plane ≃ₜ Plane) (b : Bool) :=
  (H.symm.trans (Sense.exchange (!b))) ∘ ExitOrder.read p

theorem Avoids.recovers (h : Avoids K p) (P : Projection K n) (x : K) :
    ExitOrder.read p (picture p x).1 = (view x.val).1 := by
  rw [picture_at _ P]
  exact ExitOrder.read_view _ (h.gap_pos P x) (P.unit _ x.prop)

theorem Avoids.directed (h : Avoids K p) (P : Projection K n) (t : Sense.Chart e D i H)
    (s : Fin n → Bool) (b) :
    Directed (localMap p H (s i)) (picture p ∘ e) (labels D e s (i,b)) b := by
  obtain ⟨f,w,l,g⟩ := t (b ^^ !(s i))
  have a : labels D e s (i,b) = e.symm (f half) := by
    apply e.injective
    rw [e.apply_symm_apply,l,label_at]
  rw [a]
  filter_upwards [near_ordered w] with u k
  obtain ⟨v,j,o⟩ := k
  refine ⟨_,?_,o⟩
  rw [Function.comp_apply,j,localMap,Function.comp_apply,h.recovers P,g,
    Homeomorph.trans_apply,H.symm_apply_apply]
  cases b <;> cases s i <;> rfl

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
