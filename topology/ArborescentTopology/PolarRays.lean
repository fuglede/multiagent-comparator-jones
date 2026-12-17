import ArborescentTopology.CutCircle

/-!
# A diameter chart for the two radii used to close a proper arc
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Patch
open Comparison (hemi hemi_eq hemi_wall hemi_embed)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K L : Set RoundThree} {A B : Set Ball} {S T : Set X} {x y : X}

open Ball

def squareShift : M.Marking := ⟨⟨1,1,0,1⟩,⟨0,0⟩⟩

theorem squareShift_mark (b : Bool) :
    onBoundary squareShift (by decide) (mark (false,b)) = mark (b,b) := by
  change proj (affine squareShift ((bit false:ℝ),(bit b:ℝ))) = proj ((bit b:ℝ),(bit b:ℝ))
  simp [affine,Pillow.linear,shift,squareShift,bit]

def diagScale := (1:ℝ) / Real.sqrt 2

theorem diag_sq : diagScale ^ 2 = 1/2 := by
  rw [diagScale,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

def foldDiagonal (x : Space) : Space :=
  (((x.1.1-x.1.2)/2 + diagScale*x.2,(x.1.2-x.1.1)/2 + diagScale*x.2),
    diagScale*(x.1.1+x.1.2))

theorem diagonal_squares (x : Space) : squares (foldDiagonal x) = squares x := by
  dsimp [squares,foldDiagonal]
  linarith [congrArg (fun r => r * (2*x.2^2 + (x.1.1+x.1.2)^2)) diag_sq]

theorem diagonal_inv (x : Space) : foldDiagonal (foldDiagonal x) = x := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  all_goals
    dsimp [foldDiagonal]
    linarith [congrArg (fun r => r * (x.1.1+x.1.2)) diag_sq,congrArg (fun r => r*x.2) diag_sq]

def tilt : Round ≃ₜ Round :=
  let f : Round → Round := fun x => ⟨foldDiagonal x.val,(diagonal_squares x.val).trans x.prop⟩
  have c : Continuous f := by unfold f foldDiagonal;fun_prop
  have e : Function.LeftInverse f f := fun x => Subtype.ext (diagonal_inv x.val)
  ⟨⟨f,f,e,e⟩,c,c⟩

def polarMark : Boundary ≃ₜ Boundary :=
  ((onBoundary squareShift (by decide)).trans sphere).trans (tilt.trans sphere.symm)

theorem at_pole (b : Bool) :
    (sphere (polarMark (mark (false,b)))).val = ((0,0),sign b) := by
  simp only [polarMark,Homeomorph.trans_apply,squareShift_mark,Homeomorph.apply_symm_apply]
  change foldDiagonal (sphere (mark (b,b))).val = _
  rw [sphere_mark]
  have e : sign b / Real.sqrt 2 = sign b * diagScale := by rw [diagScale];ring
  rw [e]
  simp only [foldDiagonal,sub_self,zero_div,mul_zero,add_zero,Prod.mk.injEq,true_and]
  linarith [congrArg (fun r => sign b * r) diag_sq]

def polarBlock : Ball ≃ₜ Block := (coneMap polarMark).trans blockBall

theorem polar_skin (x : Ball) : Skin (polarBlock x) ↔ x ∈ Ball.edge := by
  obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
  change Skin (blockBall (coneMap polarMark (pt r p))) ↔ level (pt r p) = 1
  rw [coneMap_pt,← ball_skin,level_pt]
  have F : (radius (pt r (polarMark p)).val) = r := congrArg Subtype.val (level_pt ..)
  rw [← radius_sq,F]
  exact ⟨fun h => Subtype.ext ((sq_eq_one_iff.mp h).resolve_right (by linarith [r.prop.1])),
    by rintro rfl;norm_num⟩

theorem polar_axis (x : Ball) : polarBlock x ∈ Set.range axis ↔ x ∈ rays := by
  obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
  change blockBall (coneMap polarMark (pt r p)) ∈ Set.range axis ↔ _
  rw [coneMap_pt,ball_axis]
  by_cases z : r = 0
  · subst r
    exact iff_of_true (by simp [pt,times]) ⟨false,0,pt_eq.mpr ⟨rfl,.inl rfl⟩⟩
  rw [rays_pt z]
  let q := sphere (polarMark p)
  have n : (r:ℝ) ≠ 0 := fun h => z (Subtype.ext h)
  change ((r:ℝ)*q.val.1.1,(r:ℝ)*q.val.1.2) = ((0:ℝ),0) ↔ _
  simp only [Prod.mk.injEq,mul_eq_zero,n,false_or]
  constructor
  · rintro ⟨a,b⟩
    have d : q.val.2 ^ 2 = 1 := by simpa [squares,a,b] using q.prop
    obtain ⟨c,e⟩ : ∃ c, sign c = q.val.2 := by
      rcases sq_eq_one_iff.mp d with h|h
      · exact ⟨true,h.symm⟩
      exact ⟨false,h.symm⟩
    refine ⟨c,polarMark.injective (sphere.injective (Subtype.ext ?_))⟩
    rw [at_pole]
    exact Prod.ext (Prod.ext a.symm b.symm) e
  rintro ⟨b,rfl⟩
  simp only [q,at_pole,and_self]

def polarEdge : Shell → Ball := polarBlock.symm ∘ Subtype.val
def polarEnd (s : I) := polarBlock.symm (axis s)

theorem polar_range : Set.range polarEnd = rays := by
  ext x
  rw [← polar_axis]
  exact ⟨by rintro ⟨s,rfl⟩;exact ⟨s,(polarBlock.apply_symm_apply _).symm⟩,
    by rintro ⟨s,h⟩;exact ⟨s,polarBlock.symm_apply_eq.mpr h⟩⟩

theorem polar_boundary (x : Ball) : x ∈ Set.range polarEdge ↔ x ∈ Ball.edge := by
  rw [← polar_skin]
  constructor
  · rintro ⟨z,rfl⟩
    rw [polarEdge,Function.comp_apply,Homeomorph.apply_symm_apply]
    exact z.prop
  exact fun h => ⟨⟨_,h⟩,polarBlock.symm_apply_apply _⟩

theorem polar_intersection (x : Ball) :
    x ∈ Ball.edge ∩ rays ↔ x = polarEnd 0 ∨ x = polarEnd 1 := by
  rw [Set.mem_inter_iff,← polar_range,← polar_skin]
  constructor
  · rintro ⟨d,s,rfl⟩
    rw [polarEnd,Homeomorph.apply_symm_apply,axis_skin] at d
    rcases d with rfl|rfl <;> simp
  rintro (rfl|rfl)
  · exact ⟨by rw [polarEnd,Homeomorph.apply_symm_apply,axis_skin];exact Or.inl rfl,0,rfl⟩
  exact ⟨by rw [polarEnd,Homeomorph.apply_symm_apply,axis_skin];exact Or.inr rfl,1,rfl⟩

end Jones.Arborescent.Pillow.Geometry.Direct
