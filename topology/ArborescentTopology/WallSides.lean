import ArborescentTopology.WallPeriod

/-!
# Separating a bicollared sphere into closed sides with prescribed boundary
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Graph

variable {W : Type} [TopologicalSpace W] [T2Space W] {h : ℝ × Boundary → W}

theorem split (v : IsOpenEmbedding h) (a : Vanishing W) :
    ∃ L R : Set W, IsClosed L ∧ IsClosed R ∧ L ∪ R = Set.univ ∧ L ∩ R = Set.range (mid h) ∧
      (∀ z, h z ∈ L ↔ z.1 ≤ 0) ∧ ∀ z, h z ∈ R ↔ 0 ≤ z.1 := by
  obtain ⟨f,c,t⟩ := wall_colors v a
  let L := {x | f x = 0}
  let R := Lᶜ ∪ Set.range (mid h)
  have l (z) : h z ∈ L ↔ z.1 ≤ 0 := by
    change f (h z) = 0 ↔ _
    simp [c,color]
  have r (z) : h z ∈ R ↔ 0 ≤ z.1 := by
    unfold R
    rw [Set.mem_union,Set.mem_compl_iff,l,mid_iff v]
    grind
  have d : Set.range (mid h) ⊆ L := by
    rintro _ ⟨p,rfl⟩
    exact (l _).mpr le_rfl
  have o := (isCompact_range (mid_embedding v).continuous).isClosed.isOpen_compl
  refine ⟨L,R,?_,?_,?_,?_,l,r⟩
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x g
    filter_upwards [t x (fun y => g (d y))] with y b
    exact fun e => g (b.symm.trans e)
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x g
    have q : x ∉ Set.range (mid h) := fun y => g (.inr y)
    have m : f x = 0 := not_not.mp fun y => g (.inl y)
    filter_upwards [t x q,o.mem_nhds q] with y b e
    exact fun n => Or.elim n (fun z => z (b.trans m)) e
  · exact Set.eq_univ_of_forall (fun _ => or_iff_not_imp_left.mpr fun g => .inl g)
  ext x
  exact ⟨fun y => Or.resolve_left y.2 (not_not.mpr y.1),fun y => ⟨d y,.inr y⟩⟩

def rimOf {L : Set W} {b : Boundary → W} (s : Set.range b ⊆ L) (p : Boundary) : L :=
  ⟨b p,s ⟨_,rfl⟩⟩

theorem side_collar (v : IsOpenEmbedding h) {L : Set W} (t : ∀ z, h z ∈ L ↔ z.1 ≤ 0)
    (s : Set.range (mid h) ⊆ L) : CollaredSide (rimOf s) := by
  let j (z : I × Boundary) : ℝ × Boundary := (z.1.val - 1,z.2)
  let k (z : I × Boundary) : L := ⟨h (j z),(t _).mpr (sub_nonpos.mpr z.1.prop.2)⟩
  have g : IsEmbedding k := by
    have c : Continuous j := by unfold j;fun_prop
    refine ((v.continuous.comp c).subtype_mk _).isClosedEmbedding ?_ |>.isEmbedding
    intro x y e
    have u : j x = j y := v.injective (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext (sub_left_inj.mp (congrArg Prod.fst u))) (congrArg (fun z : ℝ × Boundary => z.2) u)
  refine ⟨k,g,?_,fun p => Subtype.ext (congrArg h (Prod.ext (by simp [j]) rfl))⟩
  have a : k '' {z | 0 < z.1} =
      Subtype.val ⁻¹' (h '' {z | (-1:ℝ) < z.1}) := by
    ext x
    constructor
    · rintro ⟨z,d,rfl⟩
      have m : (0:ℝ) < z.1.val := d
      exact ⟨j z,show -1 < z.1.val-1 by linarith,rfl⟩
    rintro ⟨⟨w,p⟩,d,e⟩
    have m : w ≤ 0 := (t (w,p)).mp (e.symm ▸ x.prop)
    change -1 < w at d
    let r : I := ⟨w+1,by constructor <;> linarith⟩
    refine ⟨(r,p),show (0:ℝ) < w+1 by linarith,Subtype.ext ?_⟩
    exact (congrArg h (show j (r,p) = (w,p) from Prod.ext (add_sub_cancel_right ..) rfl)).trans e
  rw [a]
  exact (v.isOpenMap _ (isOpen_lt continuous_const continuous_fst)).preimage continuous_subtype_val

end Jones.Arborescent.Pillow.Geometry.Brown
