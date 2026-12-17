import ArborescentTopology.PairedExterior

/-!
# Exchanging the inside and outside of a chart sphere in a pair
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball Weave Set

def cell (a : Space → RoundThree) := range (a ∘ (Subtype.val : Ball → Space))

variable {a : Space → RoundThree} {K L : Set RoundThree} {P : Prop}

theorem cell_open_outside (v : IsOpenEmbedding a) : IsClosed (outsideCell a) :=
  (v.isOpenMap _ (isOpen_lt (show Continuous squares by unfold squares;fun_prop)
    (continuous_const (y := (1:ℝ))))).isClosed_compl

theorem in_cell (v : IsOpenEmbedding a) (x : Space) : a x ∈ cell a ↔ squares x ≤ 1 := by
  constructor
  · rintro ⟨y,e⟩
    exact v.injective e ▸ y.prop
  exact fun h => ⟨⟨x,h⟩,rfl⟩

theorem cells_all (a : Space → RoundThree) : cell a ∪ outsideCell a = univ := by
  apply eq_univ_of_forall
  intro x
  apply or_iff_not_imp_left.mpr
  rintro h ⟨y,d,rfl⟩
  exact h ⟨⟨y,le_of_lt d⟩,rfl⟩

theorem cells_meet (v : IsOpenEmbedding a) :
    cell a ∩ outsideCell a = range (fun p => a (pt 1 p).val) := by
  ext x
  constructor
  · rintro ⟨⟨y,rfl⟩,m⟩
    obtain ⟨p,rfl⟩ := (boundary y).mp (le_antisymm y.prop ((mem_outside v _).mp m))
    exact ⟨_,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨⟨pt 1 p,rfl⟩,(mem_outside v _).mpr ((boundary _).mpr ⟨p,rfl⟩).ge⟩

structure Divides (a : Space → RoundThree) (K : Set RoundThree) (P : Prop)
    (f : Model ≃ₜ RoundThree) : Prop where
  inside : ∀ x, f (hem false x) = a x.val
  outside : range (f ∘ hem true) = outsideCell a
  marked : P → ∀ i x, f (hem i x) ∈ K ↔ x.val ∈ line

theorem divide_pair (v : IsOpenEmbedding a) (k : Pairs K (Equator : Set RoundThree))
    (p : P → ∀ x, a x ∈ K ↔ x ∈ line) : ∃ f, Divides a K P f := by
  have t : ∃ g : outsideCell a ≃ₜ Ball,
      (∀ z (x : Ball), x ∈ Ball.edge → (g z = x ↔ z.val = a x.val)) ∧
      (P → ∀ z, (g z).val ∈ line ↔ z.val ∈ K) := by
    by_cases b : P
    · obtain ⟨g,e,h⟩ := outside_diameter v (p b) k
      exact ⟨g,e,fun _ => h⟩
    obtain ⟨g,e⟩ := outside_ball v
    exact ⟨g,e,fun m => (b m).elim⟩
  obtain ⟨g,e,h⟩ := t
  let i := a ∘ (Subtype.val : Ball → Space)
  let j := (Subtype.val : outsideCell a → RoundThree) ∘ g.symm
  let b := i ∘ pt 1
  have m : Fills b i := ⟨v.toIsEmbedding.comp IsEmbedding.subtypeVal,cell_open v,fun _ => rfl⟩
  have n : Fills b j := ⟨IsEmbedding.subtypeVal.comp g.symm.isEmbedding,outside_open v e,
    fun p => (e _ _ ((mem_edge _).mpr ⟨p,rfl⟩)).mp (g.apply_symm_apply _)⟩
  have d : range j = outsideCell a := by
    unfold j
    rw [g.symm.surjective.range_comp,Subtype.range_coe]
  obtain ⟨f,s,u⟩ := pair_glue m n (by rw [d];exact cells_all _) (by rw [d];exact cells_meet v)
  refine ⟨f,s,by rw [show (f ∘ hem true) = j from funext u,d],?_⟩
  intro l t x
  cases t
  · rw [s];exact p l _
  rw [u]
  exact ((h l (g.symm x)).symm.trans (by rw [g.apply_symm_apply]))

theorem Divides.cell_iff {f} (t : Divides a K P f) (z : Model) :
    f z ∈ cell a ↔ z ∈ range (hem false) := by
  have b : cell a = f '' range (hem false) := by rw [← range_comp,
    show (f ∘ hem false) = a ∘ (Subtype.val : Ball → Space) from funext t.inside];rfl
  rw [b,Screen.in_image,f.symm_apply_apply]

theorem Divides.outside_iff {f} (t : Divides a K P f) (z : Model) :
    f z ∈ outsideCell a ↔ z ∈ range (hem true) := by
  rw [← t.outside,range_comp,Screen.in_image,f.symm_apply_apply]

theorem reverse_side (i : Bool) (z : Model) :
    Screen.reversed z ∈ range (hem i) ↔ z ∈ range (hem (!i)) := by
  have e : hem i = Screen.reversed ∘ hem (!i) := by
    funext x
    rw [Function.comp_apply,Screen.reversed_hem,Bool.not_not]
  conv_lhs => rw [e,range_comp,Screen.in_image,Homeomorph.symm_apply_apply]

structure Exchange (a : Space → RoundThree) (K L : Set RoundThree) (P : Prop)
    (h : RoundThree ≃ₜ RoundThree) : Prop where
  inside : ∀ x, h x ∈ cell a ↔ x ∈ outsideCell a
  outside : ∀ x, h x ∈ outsideCell a ↔ x ∈ cell a
  fixed : ∀ x ∈ cell a ∩ outsideCell a, h x = x
  marked : P → ∀ x, h x ∈ L ↔ x ∈ K

theorem Exchange.symm {h} (e : Exchange a K L P h) : Exchange a L K P h.symm := by
  constructor
  · intro x
    rw [← e.outside,h.apply_symm_apply]
  · intro x
    rw [← e.inside,h.apply_symm_apply]
  · exact fun x k => h.symm_apply_eq.mpr (e.fixed x k).symm
  intro b x
  rw [← e.marked b,h.apply_symm_apply]

theorem exchange (v : IsOpenEmbedding a) (k : Pairs K (Equator : Set RoundThree))
    (l : Pairs L (Equator : Set RoundThree))
    (p : P → ∀ x, a x ∈ K ↔ x ∈ line) (q : P → ∀ x, a x ∈ L ↔ x ∈ line) :
    ∃ h, Exchange a K L P h := by
  obtain ⟨f,s⟩ := divide_pair v k p
  obtain ⟨g,t⟩ := divide_pair v l q
  refine ⟨f.symm.trans (Screen.reversed.trans g),?_,?_,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := f.surjective x
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,f.symm_apply_apply,t.cell_iff,
      reverse_side,s.outside_iff]
    rfl
  · intro x
    obtain ⟨z,rfl⟩ := f.surjective x
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,f.symm_apply_apply,t.outside_iff,
      reverse_side,s.cell_iff]
    rfl
  · rw [cells_meet v]
    rintro _ ⟨x,rfl⟩
    dsimp only
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,← s.inside,f.symm_apply_apply,
      Screen.reversed_hem,show hem (!false) (pt 1 x) = hem false (pt 1 x) from
        hem_eq.mpr ⟨rfl,.inr ⟨_,rfl⟩⟩,t.inside,s.inside]
  intro b x
  obtain ⟨w,rfl⟩ := f.surjective x
  obtain ⟨⟨i,z⟩,rfl⟩ := stitch_onto w
  change g (Screen.reversed (f.symm (f (hem i z)))) ∈ L ↔ f (hem i z) ∈ K
  rw [f.symm_apply_apply,Screen.reversed_hem,t.marked b,s.marked b]

end Jones.Arborescent.Pillow.Geometry.Brown
