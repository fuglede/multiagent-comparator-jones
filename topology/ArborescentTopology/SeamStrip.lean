import ArborescentTopology.PairedSwap

/-!
# A product chart on an arbitrarily thin radial collar of the Conway sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball Direct Comparison SumBall Set

def body := range (hemi false)

structure SeamStrip (d : I) (f : ℝ × Boundary → RoundThree) : Prop where
  open_chart : IsOpenEmbedding f
  at_zero : ∀ p, f (0,p) = hemi false (pt 1 p)
  below : ∀ x, f x ∈ body ↔ x.1 ≤ 0
  radial : ∀ x, ∃ i r, d < r ∧ f x = hemi i (pt r x.2)

variable {d : I}

theorem strip_level (a : d < 1) :
    ∃ s : ℝ → I, IsOpenEmbedding s ∧ (s 0).val = 1/2 ∧
      (∀ x, (s x).val ≤ 1/2 ↔ x ≤ 0) ∧
      ∀ x, d.val < 2*(s x).val ∧ d.val < 2*(1-(s x).val) := by
  let v := 1-d.val
  have p : 0 < v := sub_pos.mpr a
  let t (x : ℝ) := (1 + v * (x / denom 1 x))/2
  have c : Continuous t := by
    have := (show Continuous (denom 1) by unfold denom;fun_prop)
    unfold t
    fun_prop (disch := exact fun x => (denom_pos zero_lt_one x).ne')
  have m : StrictMono t := fun _ _ h => div_lt_div_of_pos_right (add_lt_add_right
    (mul_lt_mul_of_pos_left (denom_mono zero_lt_one h) p) _) (by norm_num)
  have g (x) : d.val < 2*t x ∧ d.val < 2*(1-t x) := by
    have l : |x / denom 1 x| < 1 := by
      rw [abs_div,abs_of_pos (denom_pos zero_lt_one x),div_lt_one (denom_pos zero_lt_one x)]
      exact lt_add_of_pos_of_le zero_lt_one (le_max_right ..)
    obtain ⟨i,j⟩ := abs_lt.mp l
    unfold t
    constructor <;> linarith [mul_lt_mul_of_pos_left i p,mul_lt_mul_of_pos_left j p,
      show v = 1-d.val from rfl]
  have z : t 0 = 1/2 := by simp [t]
  have b (x) : t x ∈ I := by
    constructor <;> linarith [(g x).1,(g x).2,d.prop.1]
  refine ⟨codRestrict t I b,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨c.subtype_mk _,fun _ _ h => m.injective (congrArg Subtype.val h),
      (line_open c m).isOpenMap.codRestrict b⟩,z,?_,g⟩
  intro x
  change t x ≤ 1/2 ↔ _
  rw [← z,m.le_iff_le]

theorem open_spokes {s : ℝ → I} (o : IsOpenEmbedding s)
    (n : ∀ x, s x ≠ 0 ∧ s x ≠ 1) :
    IsOpenEmbedding (fun z : ℝ × Boundary => Three.round (spoke (s z.1) z.2)) := by
  let f (z : I × Boundary) := spoke z.1 z.2
  have t : IsQuotientMap f := .of_surjective_continuous spoke_onto spoke_continuous
  let g := Prod.map s (id : Boundary → Boundary)
  have k : IsOpenEmbedding g := o.prodMap (.id)
  apply Three.round.isOpenEmbedding.comp (f := f ∘ g)
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨t.continuous.comp k.continuous,?_,?_⟩
  · intro x y h
    obtain ⟨a,b⟩ := spoke_eq.mp h
    exact Prod.ext (o.injective a) ((b.resolve_left (n x.1).1).resolve_left (n x.1).2)
  intro U u
  rw [image_comp]
  apply t.isOpen_preimage.mp
  have m : f ⁻¹' (f '' (g '' U)) = g '' U := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨_,⟨x,b,rfl⟩,e⟩
    obtain ⟨a,w⟩ := spoke_eq.mp e
    exact ⟨x,b,Prod.ext a ((w.resolve_left (n x.1).1).resolve_left (n x.1).2)⟩
  rw [m]
  exact k.isOpenMap _ u

theorem seam_strip (a : d < 1) : ∃ f, SeamStrip d f := by
  obtain ⟨s,o,z,b,g⟩ := strip_level a
  let f (x : ℝ × Boundary) := Three.round (spoke (s x.1) x.2)
  have n (x) : s x ≠ 0 ∧ s x ≠ 1 := by
    constructor
    · intro e
      have u := (g x).1
      rw [e,show (0 : I).val = (0:ℝ) from rfl] at u
      linarith [d.prop.1]
    intro e
    have u := (g x).2
    rw [e,show (1 : I).val = (1:ℝ) from rfl] at u
    linarith [d.prop.1]
  have low (x : ℝ × Boundary) (h : x.1 ≤ 0) : ∃ r, d < r ∧ f x = hemi false (pt r x.2) := by
    let r : I := ⟨2*(s x.1).val,by constructor <;> linarith [(s x.1).prop.1,(b x.1).mpr h]⟩
    refine ⟨r,(g _).1,?_⟩
    unfold f hemi
    rw [Function.comp_apply,hem_pt,spoke_top (s := s x.1) (r := r) rfl]
  have high (x : ℝ × Boundary) (h : 0 < x.1) :
      ∃ r, d < r ∧ r < 1 ∧ f x = hemi true (pt r x.2) := by
    have k := lt_of_not_ge (mt (b x.1).mp h.not_ge)
    let r : I := ⟨2*(1-(s x.1).val),by constructor <;> linarith [(s x.1).prop.2]⟩
    refine ⟨r,(g _).2,show 2*(1-(s x.1).val) < 1 by linarith,?_⟩
    unfold f hemi
    rw [Function.comp_apply,hem_pt,spoke_bottom (s := s x.1) (r := r) rfl]
  refine ⟨f,open_spokes o n,?_,?_,?_⟩
  · intro p
    change Three.round (spoke (s 0) p) = Three.round (hem false (pt 1 p))
    rw [hem_pt,spoke_top (s := s 0) (r := 1) (by rw [z,show (1 : I).val = (1:ℝ) from rfl];norm_num)]
  · intro x
    rcases le_or_gt x.1 0 with l|l
    · obtain ⟨r,_,t⟩ := low x l
      exact iff_of_true ⟨_,t.symm⟩ l
    obtain ⟨r,_,m,t⟩ := high x l
    rw [t]
    refine iff_of_false ?_ l.not_ge
    rintro ⟨w,u⟩
    obtain ⟨p,h⟩ := (hemi_eq.mp u.symm).2.resolve_left (by decide)
    exact m.ne (pt_eq.mp h).1.symm
  intro x
  rcases le_or_gt x.1 0 with l|l
  · exact ⟨false,low x l⟩
  obtain ⟨r,u,_,h⟩ := high x l
  exact ⟨true,r,u,h⟩

end Jones.Arborescent.Pillow.Geometry.Brown
