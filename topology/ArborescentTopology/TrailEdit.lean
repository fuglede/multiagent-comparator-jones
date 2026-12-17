import ArborescentTopology.TrailWindow

/-!
# Splice the replacement into the parametrized knot and retain its heights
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

structure Edit (F G : Angle → Space) (a b : ℝ) (f : ℝ → Plane) : Prop where
  cont : Continuous G
  outer : EqOn G F (sector a b)ᶜ
  inner : EqOn (trace G) f (Icc a b)

theorem Edge.edit (p : Edge F m o a b v w)
    (h : Bridge (room F a b) (trace F a) (trace F b) v w a b f) :
    ∃ G, Edit F G a b f := by
  let B (k : Unit × Bool) (t : ℝ) := f (mid a b + sign k.2 * t)
  have c (k) : Continuous (B k) := h.cont.comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have g (k) : B k (width a b) = front F (branch (site a b) k (width a b)) := by
    rw [branch_shift]
    change f _ = trace F _
    rcases k with ⟨_,i⟩
    cases i
    · have l : mid a b + sign false * width a b = a := by
        simp [mid,width,sign];ring
      exact l.symm ▸ h.start
    have l : mid a b + sign true * width a b = b := by
      simp [mid,width,sign];ring
    exact l.symm ▸ h.finish
  obtain ⟨j,l,y,u⟩ := p.window.glue (front_cont p.marked.cont) c
    (fun _ _ _ => by simp [B]) g
  rw [surroundings] at y
  refine ⟨fun z => (j z,(F z).2),l.prodMk p.marked.cont.snd,
    fun _ e => Prod.ext (y e) rfl,?_⟩
  intro t k
  obtain ⟨i,e⟩ := Bend.sides (t-mid a b)
  have r := u ((),i) _ ⟨abs_nonneg _,(unshift a b t).1.mp k⟩
  rw [branch_shift] at r
  change j (phase t) = f t
  simpa only [B,e,add_sub_cancel] using r

theorem Edit.marks (e : Edit F G a b f) (p : Edge F m o a b v w) (i) :
    G (m i) = F (m i) := by
  apply e.outer
  rintro ⟨u,h,k⟩
  exact p.free _ (Ioo_subset_Icc_self h) ⟨_,k.symm⟩

theorem Edit.retain (e : Edit F G a b f) (k : q ∉ phase '' Icc a b) :
    Unchanged F G q := by
  have v := ((isCompact_Icc.image phase_quotient.continuous).isClosed.isOpen_compl.mem_nhds k)
  have c : Continuous (fun t => q + phase t) := continuous_const.add phase_quotient.continuous
  have r := c.tendsto 0
  rw [show phase 0 = 0 from rfl,add_zero] at r
  filter_upwards [r v] with u h
  exact e.outer (fun j => h (image_mono Ioo_subset_Icc_self j))

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
