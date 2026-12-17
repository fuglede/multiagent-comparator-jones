import ArborescentTopology.PairedCell

/-!
# Shrinking a compact set in a chart while preserving its marked diameter
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball

theorem within_line {A : Set Space} (k : IsCompact A) {w : Space} (t : w ∈ A) (b : w ∈ line) :
    ∃ e : Space ≃ₜ Space, e w = 0 ∧ (∀ x, e x ∈ line ↔ x ∈ line) ∧ ∀ x ∈ A, squares (e x) < 1 := by
  have c : Continuous (fun x : Space => squares (x-w)) := by unfold squares;fun_prop
  obtain ⟨y,_,a⟩ := k.exists_isMaxOn ⟨w,t⟩ c.continuousOn
  let r := squares (y-w) + 1
  have d : 0 < r := add_pos_of_nonneg_of_pos (squares_nonneg _) zero_lt_one
  let e : Space ≃ₜ Space := (Homeomorph.subRight w).trans
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero d.ne'))
  refine ⟨e,by simp [e,Homeomorph.smulOfNeZero_apply],?_,?_⟩
  · intro x
    change r⁻¹ • (x.1 - w.1) = (0 : Plane) ↔ x.1 = 0
    rw [show w.1 = 0 from b,sub_zero,smul_eq_zero,or_iff_right (inv_ne_zero d.ne')]
  intro x h
  change squares (times r⁻¹ (x-w)) < 1
  rw [squares_times,inv_pow,← div_eq_inv_mul,div_lt_one (sq_pos_of_pos d)]
  have l : squares (x-w) ≤ squares (y-w) := a h
  unfold r
  nlinarith [squares_nonneg (y-w)]

variable {X : Type} [TopologicalSpace X] {K : Set X} {w : X} {f : Space → X}

theorem enclose_line {A : Set X} (b : w ∈ A) (p : ∀ x, f x ∈ A ↔ x ∈ line)
    (k : IsCompact K) (m : w ∈ K) (e : IsOpenEmbedding f) (s : K ⊆ Set.range f) :
    ∃ i : Ball → X, IsEmbedding i ∧ IsOpen (i '' Ball.edgeᶜ) ∧ i origin = w ∧
      K ⊆ i '' Ball.edgeᶜ ∧ Set.range i ⊆ Set.range f ∧
      ∀ x, i x ∈ A ↔ x.val ∈ line := by
  have t : IsCompact (f ⁻¹' K) := e.toIsEmbedding.isCompact_iff.mpr (by
    rwa [Set.image_preimage_eq_of_subset s])
  obtain ⟨x,rfl⟩ := s m
  obtain ⟨g,b,l,c⟩ := within_line t (show x ∈ f ⁻¹' K from m) ((p x).mp b)
  let h := f ∘ g.symm
  have j := e.comp g.symm.isOpenEmbedding
  refine ⟨h ∘ Subtype.val,j.toIsEmbedding.comp IsEmbedding.subtypeVal,cell_open j,?_,?_,?_,?_⟩
  · change f (g.symm 0) = f x
    rw [← b,g.symm_apply_apply]
  · intro y a
    obtain ⟨z,rfl⟩ := s a
    have d := c z a
    exact ⟨⟨g z,d.le⟩,(off_edge _).mpr d,congrArg f (g.symm_apply_apply _)⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨_,rfl⟩
  intro x
  change f (g.symm x.val) ∈ A ↔ _
  rw [p,← l,g.apply_symm_apply]

theorem shrink_diameter {A : Set Ball} (k : IsCompact A) (m : origin ∈ A)
    (t : A ⊆ Ball.edgeᶜ) {W : Set Ball} (o : IsOpen W) (u : origin ∈ W) :
    ∃ h : Ball ≃ₜ Ball, h origin = origin ∧ (∀ x ∈ Ball.edge, h x = x) ∧
      (∀ x, (h x).val ∈ line ↔ x.val ∈ line) ∧
      Set.MapsTo h A W := by
  obtain ⟨w,a,b⟩ := k.exists_isMaxOn ⟨_,m⟩ level_continuous.continuousOn
  have d : level w < 1 := lt_of_le_of_ne (level w).prop.2 (t a)
  have q : inner 0 ⊆ W := by
    intro x e
    obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
    change level (pt r p) ≤ 0 at e
    rw [level_pt] at e
    change pt r p ∈ W
    rwa [le_antisymm e (show 0 ≤ r from r.prop.1),origin_pt]
  obtain ⟨v,l,_,y⟩ := enlarge zero_lt_one o q
  obtain ⟨f,_,_,z,_⟩ := Collapse.Change.compress l d
  obtain ⟨h,j⟩ := radial_change f
  refine ⟨h,?_,?_,?_,?_⟩
  · rw [← origin_pt (mark (false,false)),j,f.zero]
  · intro x r
    obtain ⟨p,rfl⟩ := (mem_edge _).mp r
    rw [j,f.one]
  · intro x
    obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
    rw [j]
    change (f.map r : ℝ) • (sphere p).val.1 = (0:Plane) ↔ (r : ℝ) • (sphere p).val.1 = 0
    have z (t : I) : (t : ℝ) = 0 ↔ t = 0 := ⟨fun h => Subtype.ext h,by rintro rfl;rfl⟩
    simp only [smul_eq_zero,z]
    rw [show f.map r = 0 ↔ r = 0 by rw [← f.zero, f.strict.injective.eq_iff,f.zero]]
  rintro x a
  obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
  apply y
  have g : level (pt r p) ≤ level w := b a
  change level (h (pt r p)) ≤ v
  rw [j,level_pt]
  rw [level_pt] at g
  exact (f.strict.monotone g).trans z

variable [CompactSpace X] [T2Space X]

theorem shrink_marked {A W S : Set X} (k : IsCompact A) {w : X} (m : w ∈ A)
    {f : Space → X} (v : IsOpenEmbedding f) (s : A ⊆ Set.range f)
    (a : w ∈ S) (pair : ∀ x, f x ∈ S ↔ x ∈ line) (u : IsOpen W) (p : w ∈ W) :
    ∃ h : X ≃ₜ X, h w = w ∧ (∀ x ∉ Set.range f, h x = x) ∧
      (∀ x, h x ∈ S ↔ x ∈ S) ∧ Set.MapsTo h A W := by
  obtain ⟨i,b,o,j,d,e,ip⟩ := enclose_line a pair k m v s
  have t : IsCompact (i ⁻¹' A) := b.isCompact_iff.mpr (by
    rwa [Set.image_preimage_eq_of_subset (d.trans (Set.image_subset_range _ _))])
  have n : i ⁻¹' A ⊆ Ball.edgeᶜ := by
    intro x g
    obtain ⟨y,a,z⟩ := d g
    exact b.injective z ▸ a
  obtain ⟨l,r,g,lp,a⟩ := shrink_diameter t (show i origin ∈ A by rwa [j]) n
    (u.preimage b.continuous) (show i origin ∈ W by rwa [j])
  obtain ⟨h,c,q⟩ := extend_ball b o l g
  refine ⟨h,by rw [← j,c,r],fun x z => q x (fun y => z (e y)),?_,?_⟩
  · intro x
    by_cases t : x ∈ Set.range i
    · obtain ⟨x,rfl⟩ := t
      rw [c,ip,ip,lp]
    rw [q x t]
  intro x y
  obtain ⟨w,_,rfl⟩ := d y
  rw [c]
  exact a y

end Jones.Arborescent.Pillow.Geometry.Brown
