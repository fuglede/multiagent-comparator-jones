import ArborescentTopology.BranchMap

/-!
# The pillowcase as the quotient of a two-torus branched at its four marks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

abbrev Torus := Angle × Angle

theorem two_pos : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
attribute [local instance] two_pos

theorem circle_cover : IsCoveringMap phase := AddCircle.isCoveringMap_coe (2 : ℝ)

def wrap : Plane → Torus := Prod.map phase phase

theorem wrap_quotient : IsOpenQuotientMap wrap := phase_quotient.prodMap phase_quotient

theorem wrap_neg (x : Plane) : wrap (neg x) = -wrap x := rfl

theorem wrap_eq {x y : Plane} : wrap x = wrap y ↔ ∃ k, x = period y k := by
  change (phase x.1,phase x.2) = (phase y.1,phase y.2) ↔ _
  rw [Prod.mk.injEq,phase_iff,phase_iff]
  constructor
  · rintro ⟨⟨a,p⟩,⟨b,q⟩⟩
    exact ⟨⟨a,b⟩,Prod.ext p q⟩
  rintro ⟨k,rfl⟩
  exact ⟨⟨k.q,rfl⟩,⟨k.p,rfl⟩⟩

theorem wrap_period (x : Plane) (k : V) : wrap (period x k) = wrap x := wrap_eq.mpr ⟨k,rfl⟩

def forget (a : Torus) := proj (Function.surjInv wrap_quotient.surjective a)

theorem forget_wrap (x : Plane) : forget (wrap x) = proj x := by
  obtain ⟨k,e⟩ := wrap_eq.mp (Function.rightInverse_surjInv wrap_quotient.surjective (wrap x))
  exact proj_eq.mpr ⟨k,Or.inl e⟩

theorem forget_continuous : Continuous forget :=
  wrap_quotient.isQuotientMap.continuous_iff.mpr (by
    rw [show forget ∘ wrap = proj from funext forget_wrap]
    exact projection.continuous)

theorem forget_onto : Function.Surjective forget := by
  intro p
  obtain ⟨z,rfl⟩ := projection.surjective p
  exact ⟨_,forget_wrap z⟩

theorem forget_eq (x y : Torus) : forget x = forget y ↔ x = y ∨ x = -y := by
  obtain ⟨a,rfl⟩ := wrap_quotient.surjective x
  obtain ⟨b,rfl⟩ := wrap_quotient.surjective y
  rw [forget_wrap,forget_wrap,proj_eq,← wrap_neg,wrap_eq,wrap_eq]
  exact exists_or

def halfPoint (b : Bool) := phase (bit b)

theorem halfPoint_fixed (b : Bool) : -halfPoint b = halfPoint b := by
  change phase (-(bit b : ℝ)) = phase (bit b)
  rw [phase_iff]
  cases b
  · exact ⟨0,by simp [bit]⟩
  · exact ⟨-1,by norm_num [bit]⟩

theorem phase_fixed (a : Angle) : -a = a ↔ ∃ b, a = halfPoint b := by
  constructor
  · obtain ⟨v,rfl⟩ := phase_quotient.surjective a
    change phase (-v) = phase v → _
    intro h
    obtain ⟨k,e⟩ := phase_iff.mp h
    have d : -(↑k:ℝ) = v := by linarith
    rcases (show ∃ b : Bool, -k = (if b then 1 else 0 : ℤ) + 2*((-k)/2) by
      by_cases t : -k%2 = 0
      · exact ⟨false,by simp;omega⟩
      · exact ⟨true,by simp;omega⟩) with ⟨b,f⟩
    refine ⟨b,phase_iff.mpr ⟨(-k)/2,?_⟩⟩
    rw [← d]
    have g := congrArg (fun z : ℤ => (z:ℝ)) f
    cases b <;> simpa [bit] using g
  · rintro ⟨b,rfl⟩
    exact halfPoint_fixed b

theorem four_marks (x : Torus) : forget x ∈ Ball.corners ↔ -x = x := by
  change Path.Corner (forget x) ↔ _
  rw [marked_iff]
  have e (i j) : forget (halfPoint i,halfPoint j) = mark (i,j) :=
    forget_wrap (bit i,bit j)
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    have t : -(halfPoint i,halfPoint j) = (halfPoint i,halfPoint j) :=
      Prod.ext (halfPoint_fixed i) (halfPoint_fixed j)
    rw [← e,eq_comm,forget_eq,t,or_self] at h
    exact h.symm ▸ t
  · rintro g
    obtain ⟨i,h⟩ := (phase_fixed x.1).mp (congrArg Prod.fst g)
    obtain ⟨j,l⟩ := (phase_fixed x.2).mp (congrArg Prod.snd g)
    exact ⟨(i,j),(e i j).symm.trans (congrArg forget (Prod.ext h.symm l.symm))⟩

theorem pillow : BranchMap forget Neg.neg Ball.corners :=
  ⟨.of_surjective_continuous forget_onto forget_continuous,continuous_neg,neg_neg,
    forget_eq,four_marks⟩

theorem punctured : IsCoveringMapOn forget Ball.cornersᶜ := pillow.covering

end Jones.Arborescent.Pillow.Geometry.Branched
