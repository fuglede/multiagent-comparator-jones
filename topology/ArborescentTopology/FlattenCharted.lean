import ArborescentTopology.FlattenAxes

/-!
# The planarized crossing charts have positive angular degree at every labelled site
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

variable {H : Plane ≃ₜ Plane} {i : Fin n}

theorem point_eq (D : Crossings K n) (i : Fin n) (b : Bool) :
    view (D.atVisit (i,b)).val = view (D.hi i).val := by
  cases b
  · rfl
  exact (D.same i).symm

theorem center (t : Sense.Chart e D i H) : H 0 = (view (D.hi i).val).1 := by
  obtain ⟨f,_,a,w⟩ := t false
  have v := w half
  rw [LocalCrossing.axis_half,a,point_eq] at v
  exact v.symm

theorem Avoids.charted_at (h : Avoids K p) (P : Projection K n) (D : Crossings K n)
    (e : Angle ≃ₜ K) (i : Fin n) :
    ChartsAt (picture p ∘ e) (labels D e (Sense.signAt e D)) i := by
  obtain ⟨H,t⟩ := Sense.chart_exists P e D i
  let s := Sense.signAt e D
  refine ⟨localMap p H (s i),?_,h.directed P t s⟩
  let x := (D.hi i).val
  have b : (view x).2 ≠ 0 :=
    (P.transverse _ (show view x ∈ doubles view K from
      ⟨_,(D.hi i).prop,_,(D.lo i).prop,mt Subtype.ext (D.disjoint i i),rfl,(D.same i).symm⟩)).1
  have l := h.gap_pos P (D.hi i)
  have v : ((picture p ∘ e) (labels D e s (i,false))).1 = outline p (view x) := by
    rw [Function.comp_apply,label_at,picture_at p P,point_eq]
  have z : axial (outline p (view x)) ≠ 0 :=
    fun m => b (by rw [← axial_gap l,m,mul_zero])
  have k : decide (axial (outline p (view x)) < 0) = Sense.face D i := by
    unfold Sense.face
    congr 1
    apply propext
    rw [← mul_lt_mul_iff_right₀ l,mul_zero,axial_gap l]
  change ExitOrder.Positive (localMap p H (s i)) ((picture p ∘ e) (labels D e s (i,false))).1
  rw [v]
  apply ExitOrder.calibrated z
  · rw [ExitOrder.read_view _ l (P.unit _ (D.hi i).prop),Homeomorph.trans_apply,
      ← center t,H.symm_apply_apply]
    cases s i <;> rfl
  rw [Sense.product,Sense.inverse,Sense.exchange_parity,k]
  unfold s
  rw [t.sign]
  cases Sense.reverses H <;> cases Sense.face D i <;> rfl

theorem Avoids.charted (h : Avoids K p) (P : Projection K n) (D : Crossings K n)
    (e : Angle ≃ₜ K) :
    Charted (picture p ∘ e) (labels D e (Sense.signAt e D)) (Sense.signAt e D) :=
  ⟨h.marked P D e _,h.charted_at P D e⟩

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
