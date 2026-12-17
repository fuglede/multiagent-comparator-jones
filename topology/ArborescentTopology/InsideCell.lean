import ArborescentTopology.RoundCell
import ArborescentTopology.Relevel

/-!
# Enclosing a compact subset of an open three-cell in a closed ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball

def origin : Ball := ⟨0,by norm_num [squares]⟩

theorem origin_pt (p : Boundary) : pt 0 p = origin := by
  apply Subtype.ext
  simp [pt,times,origin]

theorem off_edge (x : Ball) : x ∈ Ball.edgeᶜ ↔ squares x.val < 1 := by
  rw [Set.mem_compl_iff,mem_edge,← boundary]
  exact ⟨lt_of_le_of_ne x.prop,fun h => h.ne⟩

theorem within {A : Set Space} (k : IsCompact A) {w : Space} (t : w ∈ A) :
    ∃ e : Space ≃ₜ Space, e w = 0 ∧ ∀ x ∈ A, squares (e x) < 1 := by
  have c : Continuous (fun x : Space => squares (x-w)) := by unfold squares;fun_prop
  obtain ⟨y,_,a⟩ := k.exists_isMaxOn ⟨w,t⟩ c.continuousOn
  let r := squares (y-w) + 1
  have d : 0 < r := add_pos_of_nonneg_of_pos (squares_nonneg _) zero_lt_one
  let e : Space ≃ₜ Space := (Homeomorph.subRight w).trans
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero d.ne'))
  refine ⟨e,by simp [e,Homeomorph.smulOfNeZero_apply],?_⟩
  intro x h
  change squares (times r⁻¹ (x-w)) < 1
  rw [squares_times,inv_pow,← div_eq_inv_mul,div_lt_one (sq_pos_of_pos d)]
  have l : squares (x-w) ≤ squares (y-w) := a h
  unfold r
  nlinarith [squares_nonneg (y-w)]

variable {X : Type} [TopologicalSpace X] {K : Set X} {w : X} {f : Space → X}

theorem cell_open (e : IsOpenEmbedding f) :
    IsOpen ((f ∘ (Subtype.val : Ball → Space)) '' Ball.edgeᶜ) := by
  have h : Subtype.val '' Ball.edgeᶜ = {x : Space | squares x < 1} := by
    ext x
    constructor
    · rintro ⟨y,a,rfl⟩
      exact (off_edge _).mp a
    intro b
    exact ⟨⟨x,le_of_lt b⟩,(off_edge _).mpr b,rfl⟩
  rw [Set.image_comp,h]
  exact e.isOpenMap _ (isOpen_lt (by unfold squares;fun_prop) continuous_const)

theorem enclose (k : IsCompact K) (m : w ∈ K) (e : IsOpenEmbedding f) (s : K ⊆ Set.range f) :
    ∃ i : Ball → X, IsEmbedding i ∧ IsOpen (i '' Ball.edgeᶜ) ∧ i origin = w ∧
      K ⊆ i '' Ball.edgeᶜ ∧ Set.range i ⊆ Set.range f := by
  have t : IsCompact (f ⁻¹' K) := e.toIsEmbedding.isCompact_iff.mpr (by
    rwa [Set.image_preimage_eq_of_subset s])
  obtain ⟨x,rfl⟩ := s m
  obtain ⟨g,b,c⟩ := within t (show x ∈ f ⁻¹' K from m)
  let h := f ∘ g.symm
  have j := e.comp g.symm.isOpenEmbedding
  refine ⟨h ∘ Subtype.val,j.toIsEmbedding.comp IsEmbedding.subtypeVal,cell_open j,?_,?_,?_⟩
  · change f (g.symm 0) = f x
    rw [← b,g.symm_apply_apply]
  · intro y a
    obtain ⟨z,rfl⟩ := s a
    have d := c z a
    exact ⟨⟨g z,d.le⟩,(off_edge _).mpr d,congrArg f (g.symm_apply_apply _)⟩
  rintro _ ⟨y,rfl⟩
  exact ⟨_,rfl⟩

end Jones.Arborescent.Pillow.Geometry.Brown
