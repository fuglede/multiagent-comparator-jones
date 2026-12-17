import ArborescentTopology.TrailEdit

/-!
# The edited arc has the same marked crossing data and ambient knot type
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

theorem Edit.fiber (e : Edit F G a b f)
    (h : Bridge (room F a b) (trace F a) (trace F b) v w a b f) {z : Angle}
    (t : front G q = front G z) : q = z ∨ front F q = front F z := by
  have g : ∀ u ∈ sector a b, front G u ∈ room F a b := by
    rintro _ ⟨s,k,rfl⟩
    change trace G s ∈ _
    rw [e.inner (Ioo_subset_Icc_self k)]
    exact h.inside k
  by_cases l : q ∈ sector a b
  · have j : z ∈ sector a b := by
      by_contra v
      exact g q l ⟨z,v,(congrArg Prod.fst (e.outer v)).symm.trans t.symm⟩
    obtain ⟨u,i,rfl⟩ := l
    obtain ⟨s,k,rfl⟩ := j
    have d := Ioo_subset_Icc_self i
    have r := Ioo_subset_Icc_self k
    change trace G u = trace G s at t
    rw [e.inner d,e.inner r] at t
    exact .inl (congrArg phase (h.simple d r t))
  have j : z ∉ sector a b := fun u => g z u
    ⟨q,l,(congrArg Prod.fst (e.outer l)).symm.trans t⟩
  exact .inr ((congrArg Prod.fst (e.outer l)).symm.trans (t.trans
    (congrArg Prod.fst (e.outer j))))

theorem Edit.marked (e : Edit F G a b f) (p : Edge F m o a b v w)
    (h : Bridge (room F a b) (trace F a) (trace F b) v w a b f) :
    Marked G m o := by
  refine ⟨e.cont,p.marked.distinct,fun _ _ t =>
    (e.fiber h t).elim Or.inl (p.marked.fibers _ _),fun i => ?_,fun i => ?_⟩
  · rw [e.marks p,e.marks p,p.marked.crosses]
  rw [e.marks p,e.marks p]
  exact p.marked.depth _

theorem Edit.ambient (e : Edit F G a b f) (p : Edge F m o a b v w)
    (h : Bridge (room F a b) (trace F a) (trace F b) v w a b f) :
    Ambient (knot F) (knot G) := by
  refine p.window.isotope (o:=fun _ => true) p.marked (e.marked p h)
    (Function.injective_of_subsingleton _) (fun i j r =>
      (p.mid_free i ⟨j,r.symm⟩).elim) ?_
  intro q y
  rw [surroundings] at y
  exact congrArg Prod.fst (e.outer y).symm

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
