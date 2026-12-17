import ArborescentTopology.PairedUnknot

/-!
# A connected set with a planar double cover contains at most one branch value
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

variable {A : Set Boundary}

def inversion (A : Set Boundary) (x : forget ⁻¹' A) : forget ⁻¹' A :=
  ⟨-x.val,show forget (-x.val) ∈ A by rw [show forget (-x.val) = forget x.val from pillow.over _];exact x.prop⟩

theorem inversion_cont (A) : Continuous (inversion A) :=
  continuous_subtype_val.neg.subtype_mk _

theorem pillow_connected (k : IsCompact A) (c : IsConnected A) (j : (A ∩ Ball.corners).Nonempty) :
    ConnectedSpace (forget ⁻¹' A) := by
  have := isCompact_iff_compactSpace.mp (k.isClosed.preimage forget_continuous).isCompact
  have := isConnected_iff_connectedSpace.mp c
  have s : Function.Surjective (A.restrictPreimage forget) := by
    rintro ⟨x,b⟩
    obtain ⟨y,rfl⟩ := forget_onto x
    exact ⟨⟨y,b⟩,rfl⟩
  have h : BranchMap (A.restrictPreimage forget) (inversion A) (Subtype.val ⁻¹' Ball.corners) := by
    refine ⟨.of_surjective_continuous s forget_continuous.restrictPreimage,inversion_cont A,
      fun x => Subtype.ext (neg_neg x.val),?_,?_⟩
    · intro x y
      simp only [Subtype.ext_iff]
      exact forget_eq _ _
    intro x
    rw [Subtype.ext_iff]
    exact four_marks _
  obtain ⟨p,a,b⟩ := j
  exact h.connected ⟨⟨p,a⟩,b⟩

theorem lifted_coordinate [PreconnectedSpace (forget ⁻¹' A)]
    (v : Torus → Angle) (n : ∀ x, v (-x) = -v x)
    {g : (forget ⁻¹' A) → ℝ} (u : Continuous g) (e : ∀ x, phase (g x) = v x.val)
    {x y : forget ⁻¹' A} (a : inversion A x = x) (b : inversion A y = y) :
    v x.val = v y.val := by
  let f (z) := g z + g (inversion A z)
  have h (z) : phase (f z) = 0 := by
    change phase (g z) + phase (g (inversion A z)) = 0
    rw [e,e]
    change v z.val + v (-z.val) = 0
    rw [n,add_neg_cancel]
  have t := circle_cover.eq_of_comp_eq (u.add (u.comp (inversion_cont A)))
    (continuous_const (y := f x)) (funext fun z => (h z).trans (h x).symm) x rfl
  have d : g y + g (inversion A y) = g x + g (inversion A x) := congrFun t y
  rw [b,a] at d
  rw [← e,← e,show g x = g y by linarith]

theorem one_mark (k : IsCompact A) (c : IsConnected A)
    {j : Plane → Torus} (h : IsEmbedding j) (s : forget ⁻¹' A ⊆ range j) :
    (A ∩ Ball.corners).Subsingleton := by
  intro p a q b
  have := pillow_connected k c ⟨p,a⟩
  obtain ⟨x,rfl⟩ := forget_onto p
  obtain ⟨y,rfl⟩ := forget_onto q
  let X : forget ⁻¹' A := ⟨x,a.1⟩
  let Y : forget ⁻¹' A := ⟨y,b.1⟩
  have i : inversion A X = X := Subtype.ext ((four_marks _).mp a.2)
  have l : inversion A Y = Y := Subtype.ext ((four_marks _).mp b.2)
  have coord (v : Torus → Angle) (d : Continuous v) (n : ∀ x, v (-x) = -v x) :
      v x = v y := by
    obtain ⟨g,u,e⟩ := plane_log (d.comp h.continuous)
    let z : (forget ⁻¹' A) → range j := Set.inclusion s
    have r : Continuous z := continuous_subtype_val.subtype_mk _
    refine lifted_coordinate v n (u.comp (h.toHomeomorph.symm.continuous.comp r)) ?_ i l
    intro w
    rw [Function.comp_apply,Function.comp_apply,e,Function.comp_apply]
    exact congrArg v (congrArg Subtype.val (h.toHomeomorph.apply_symm_apply (z w)))
  exact congrArg forget (Prod.ext (coord _ continuous_fst (fun _ => rfl))
    (coord _ continuous_snd (fun _ => rfl)))

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
