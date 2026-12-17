import ArborescentTopology.CrossPolytope

/-!
# Exchanging the binding of the pretzel diagram for the braid axis
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

section
attribute [local irreducible] leaf around page

theorem book_chart (f : Angle ≃ₜ Angle) :
    ∃ e : Model ≃ₜ Shell, ∀ s d, e (page s d) = leaf (f (around s)) d := by
  let g (z : I × Diamond) := leaf (f (around z.1)) z.2
  have v : IsQuotientMap g := by
    let k (z : I × Diamond) := (f (around z.1),z.2)
    have c : Continuous k :=
      (f.continuous.comp (around_cont.comp continuous_fst)).prodMk continuous_snd
    have d : Continuous g := leaf_cont.comp c
    refine .of_surjective_continuous ?_ d
    intro x
    obtain ⟨a,d,rfl⟩ := leaf_onto x
    obtain ⟨a,rfl⟩ := f.surjective a
    obtain ⟨s,rfl⟩ := around_onto a
    exact ⟨(s,d),rfl⟩
  have k (x y : I × Diamond) : page x.1 x.2 = page y.1 y.2 ↔ g x = g y := by
    unfold g
    rw [page_eq,leaf_eq,f.injective.eq_iff,around_eq]
  obtain ⟨e,j⟩ := common_quotient page_quotient v k
  exact ⟨e,fun s d => j (s,d)⟩

end

def axes (x : Shell) : Shell :=
  ⟨((x.val.1.2,-x.val.2.1),(x.val.1.1,x.val.2.2)),by
    have e := x.prop
    simp only [length,abs_neg] at *
    linarith⟩

def undoAxes (x : Shell) : Shell :=
  ⟨((x.val.2.1,x.val.1.1),(-x.val.1.2,x.val.2.2)),by
    have e := x.prop
    simp only [length,abs_neg] at *
    linarith⟩

def changeAxis : Shell ≃ₜ Shell where
  toFun := axes
  invFun := undoAxes
  left_inv x := Subtype.ext (by simp [axes,undoAxes])
  right_inv x := Subtype.ext (by simp [axes,undoAxes])
  continuous_toFun := by unfold axes;fun_prop
  continuous_invFun := by unfold undoAxes;fun_prop

def sweep : Angle ≃ₜ Angle where
  toFun a := phase (-1/4) - a
  invFun a := phase (-1/4) - a
  left_inv a := sub_sub_cancel _ _
  right_inv a := sub_sub_cancel _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def source : Model ≃ₜ Shell := (book_chart (.refl _)).choose.trans changeAxis
def target : Model ≃ₜ Shell := (book_chart sweep).choose

theorem source_page (s : I) (d : Diamond) :
    (source (page s d)).val =
      (((1-SumBall.norm d.val)*(point (around s)).2,-d.val.1/2),
        ((1-SumBall.norm d.val)*(point (around s)).1,d.val.2)) := by
  rw [source,Homeomorph.trans_apply,(book_chart _).choose_spec]
  exact Prod.ext (Prod.ext rfl (neg_div ..).symm) rfl

theorem target_page (s : I) (d : Diamond) :
    (target (page s d)).val =
      (radial (1-SumBall.norm d.val) (sweep (around s)),flatDisk d) := by
  rw [target,(book_chart _).choose_spec]
  rfl

def ray4 (a c b z : ℝ) : Plane × Plane :=
  let v := |a| + |c| + |b| + |z|
  ((a/v,c/v),(b/v,z/v))

theorem target_ray (s : I) (p : Plane) :
    let a := point (sweep (around s))
    (target (page s (diskPoint p))).val = ray4 a.1 a.2 p.1 p.2 := by
  have v := point_length (sweep (around s))
  unfold length at v
  rw [target_page]
  change (radial (1-SumBall.norm (inside p)) _,((inside p).1/2,(inside p).2)) = _
  dsimp only [ray4]
  rw [v,gap,radial,inside]
  simp only [weight,div_eq_mul_inv]
  ring_nf

end Jones.Arborescent.Pillow.Geometry.Weave
