import ArborescentTopology.PlaneLifts

/-!
# Every overlap in a finite cover without triple points is a separating edge
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

variable {R : Set (Set Plane)} {A B : Set Plane}

def EdgesSeparate (R : Set (Set Plane)) :=
  ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).Nonempty →
    ∃ S : Set (Set Plane), A ∈ S ∧ B ∉ S ∧
      ∀ C ∈ R, C ∈ S → ∀ D ∈ R, D ∉ S → (C ∩ D).Nonempty → C = A ∧ D = B

def NoTriple (R : Set (Set Plane)) :=
  ∀ A ∈ R, ∀ B ∈ R, ∀ C ∈ R, ∀ x ∈ A, x ∈ B → x ∈ C → A = B ∨ A = C ∨ B = C

theorem same_lift (c : IsPreconnected A) {f g : Plane → ℝ} (a : Continuous f) (b : Continuous g)
    (h : ∀ x ∈ A, phase (f x) = phase (g x)) {x y : Plane} (m : x ∈ A) (n : y ∈ A) :
    f x - g x = f y - g y := by
  have := isPreconnected_iff_preconnectedSpace.mp c
  have t : phase (f x - g x) = 0 := by
    change phaseMap (_ - _) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (h x m)
  have e : phase ∘ (f ∘ (Subtype.val : A → Plane)) =
      phase ∘ (fun z : A => g z.val + (f x - g x)) := by
    funext z
    change phase (f z.val) = phaseMap (_ + _)
    rw [map_add,show phaseMap (f x-g x) = 0 from t,add_zero]
    exact h _ z.prop
  have u := circle_cover.eq_of_comp_eq (a.comp continuous_subtype_val)
    ((b.comp continuous_subtype_val).add continuous_const) e ⟨x,m⟩
      (show f x = g x + (f x - g x) by ring)
  have l : f y = g y + (f x-g x) := congrFun u ⟨y,n⟩
  linarith

theorem separate (r : R.Finite) (k : ∀ A ∈ R, IsClosed A) (c : ∀ A ∈ R, IsPreconnected A)
    (t : NoTriple R) (v : Logs (⋃₀ R)) : EdgesSeparate R := by
  classical
  rintro A a B b d ⟨p,h,j⟩
  let L := R \ {A}
  let U := ⋃₀ L
  let V := ⋃₀ (L \ {B})
  have o : IsClosed U := r.sdiff.isClosed_sUnion (fun D m => k D m.1)
  have q : IsClosed V := r.sdiff.sdiff.isClosed_sUnion (fun D m => k D m.1.1)
  have m : Disjoint (A ∩ V) (A ∩ B) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨w,C,⟨⟨z,l⟩,s⟩,y⟩ ⟨_,n⟩
    exact (t A a B b C z x w n y).elim d
      (fun e => e.elim (fun f => l f.symm) (fun f => s f.symm))
  obtain ⟨u,i,o',_⟩ := exists_continuous_zero_one_of_isClosed ((k _ a).inter q)
    ((k _ a).inter (k _ b)) m
  let w (x) := 2*u x
  have wc : Continuous w := continuous_const.mul u.continuous
  have low {x C} (s : C ∈ L) (y : C ≠ B) (e : x ∈ A) (l : x ∈ C) : w x = 0 := by
    rw [show w x = 2*u x from rfl,show u x = 0 from i ⟨e,C,⟨s,y⟩,l⟩,mul_zero]
  have high {x} (e : x ∈ A) (l : x ∈ B) : w x = 2 := by
    rw [show w x = 2*u x from rfl,show u x = 1 from o' ⟨e,l⟩,mul_one]
  let F := A.piecewise (phase ∘ w) (fun _ => phase 0)
  have onA (x) (y : x ∈ A) : F x = phase (w x) := Set.piecewise_eq_of_mem _ _ _ y
  have onU (x) (y : x ∈ U) : F x = phase 0 := by
    by_cases e : x ∈ A
    · rw [onA _ e]
      obtain ⟨D,s,l⟩ := y
      by_cases z : D = B
      · rw [high e (z ▸ l)]
        exact phase_iff.mpr ⟨1,by norm_num⟩
      rw [low s z e l]
    exact Set.piecewise_eq_of_notMem _ _ _ e
  have g : ContinuousOn F (⋃₀ R) := by
    rw [show ⋃₀ R = A ∪ U from (congrArg (fun S => ⋃₀ S) (Set.insert_sdiff_self_of_mem a)).symm.trans
      (Set.sUnion_insert _ _)]
    exact ((phase_quotient.continuous.comp wc).continuousOn.congr (fun x z => onA x z)).union_of_isClosed
      (continuousOn_const.congr (fun x z => onU x z)) (k A a) o
  obtain ⟨f,l,e⟩ := v F g
  have y (x) (z : x ∈ A) : f x = f p - 2 + w x := by
    have H := same_lift (c _ a) l wc (fun x a' =>
      (e x (Set.subset_sUnion_of_mem a a')).trans (onA x a')) z h
    linarith [high h j]
  have s (C) (m : C ∈ L) {x z} (hx : x ∈ C) (hz : z ∈ C) : f x = f z := by
    have H := same_lift (c _ m.1) l (continuous_const (y := (0:ℝ))) (fun x a' =>
      (e x (Set.subset_sUnion_of_mem m.1 a')).trans (onU x (Set.subset_sUnion_of_mem m a'))) hx hz
    simpa using H
  let S := {C | C = A ∨ ∃ x ∈ C, f x = f p - 2}
  refine ⟨S,.inl rfl,?_,?_⟩
  · rintro (z|⟨x,t,n⟩)
    · exact d z.symm
    linarith [s B ⟨b,Ne.symm d⟩ t j]
  rintro C m w' D n t' ⟨x,hx,hD⟩
  have dl : D ∈ L := ⟨n,fun a' => t' (.inl a')⟩
  have ne : f x ≠ f p - 2 := fun w => t' (.inr ⟨x,hD,w⟩)
  by_cases z : C = A
  · subst C
    refine ⟨rfl,Classical.byContradiction fun a' => ne (by rw [y x hx,low dl a' hx hD,add_zero])⟩
  obtain ⟨u,i,j⟩ := Or.resolve_left w' z
  exact (ne ((s C ⟨m,z⟩ hx i).trans j)).elim

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
