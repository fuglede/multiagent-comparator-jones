import ArborescentTopology.PairedCollar

/-!
# The outside of a chart ball meeting a round unknot in its diameter
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball Weave

variable {a : Space → RoundThree}

theorem outer_line (v : IsOpenEmbedding a) {K : Set RoundThree}
    (j : ∀ x, a x ∈ K ↔ x ∈ line) :
    ∃ h : I × Boundary → outsideCell a, IsEmbedding h ∧ IsOpen (h '' {z | 0 < z.1}) ∧
      (∀ p, h (1,p) = outerSurface v p) ∧ ∀ t p, (h (t,p)).val ∈ K ↔ (sphere p).val ∈ line := by
  let h (z : I × Boundary) : outsideCell a :=
    ⟨a (times (2-z.1.val) (sphere z.2).val),(mem_outside v _).mpr (by
      rw [squares_times,(sphere z.2).prop,mul_one]
      nlinarith [z.1.prop.2])⟩
  have c : Continuous h := by
    apply Continuous.subtype_mk
    apply v.continuous.comp
    unfold times
    fun_prop
  have i : Function.Injective h := by
    rintro ⟨t,p⟩ ⟨s,q⟩ e
    have g : times (2-t.val) (sphere p).val = times (2-s.val) (sphere q).val :=
      v.injective (congrArg Subtype.val e)
    have b := congrArg squares g
    rw [squares_times,squares_times,(sphere p).prop,(sphere q).prop] at b
    have m : t = s := Subtype.ext (by nlinarith [t.prop.2,s.prop.2])
    subst s
    have n : 2-t.val ≠ 0 := by linarith [t.prop.2]
    simp only [times,Prod.mk.injEq] at g
    exact Prod.ext rfl (sphere.injective (Subtype.ext (Prod.ext (Prod.ext
      (mul_left_cancel₀ n g.1.1) (mul_left_cancel₀ n g.1.2)) (mul_left_cancel₀ n g.2))))
  refine ⟨h,(c.isClosedEmbedding i).isEmbedding,?_,fun p => Subtype.ext (by
    norm_num [h,times,outerSurface]),?_⟩
  case refine_2 =>
    intro t p
    change a (times (2-t.val) (sphere p).val) ∈ K ↔ _
    rw [j]
    change (2-t.val) • (sphere p).val.1 = (0:Plane) ↔ (sphere p).val.1 = 0
    rw [smul_eq_zero,or_iff_right (by linarith [t.prop.2])]
  have e : h '' {z | 0 < z.1} =
      Subtype.val ⁻¹' (a '' {x : Space | squares x < 4}) := by
    ext z
    constructor
    · rintro ⟨⟨t,p⟩,m,rfl⟩
      refine ⟨times (2-t.val) (sphere p).val,?_,rfl⟩
      change squares _ < 4
      rw [squares_times,(sphere p).prop]
      have r : 0 < t.val := m
      nlinarith [t.prop.2,mul_nonneg r.le (sub_nonneg.mpr t.prop.2)]
    rintro ⟨x,d,g⟩
    have l := (mem_outside v x).mp (g.symm ▸ z.prop)
    have s : radius x ^ 2 = squares x := Real.sq_sqrt (squares_nonneg x)
    have u : 1 ≤ radius x := Real.one_le_sqrt.mpr l
    have r : radius x < 2 := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)).mpr
      (by norm_num;exact d)
    let t : I := ⟨2-radius x,by constructor <;> linarith⟩
    let y : Round := ⟨scale x (radius x),by rw [squares_scale,s,div_self (by linarith)]⟩
    refine ⟨(t,sphere.symm y),show 0 < (2-radius x) by linarith,Subtype.ext ?_⟩
    change a (times (2-(2-radius x)) (sphere (sphere.symm y)).val) = z.val
    rw [Homeomorph.apply_symm_apply,sub_sub_cancel,← g]
    have n : radius x ≠ 0 := by linarith
    exact congrArg a (Prod.ext (Prod.ext (mul_div_cancel₀ _ n) (mul_div_cancel₀ _ n))
      (mul_div_cancel₀ _ n))
  rw [e]
  exact (v.isOpenMap _ (isOpen_lt (by unfold squares;fun_prop) continuous_const)).preimage
    continuous_subtype_val

theorem outside_open (v : IsOpenEmbedding a) {g : outsideCell a ≃ₜ Ball}
    (e : ∀ z (x : Ball), x ∈ Ball.edge → (g z = x ↔ z.val = a x.val)) :
    IsOpen ((Subtype.val ∘ g.symm) '' Ball.edgeᶜ) := by
  let l := a ∘ (Subtype.val : Ball → Space)
  suffices d : (Subtype.val ∘ g.symm) '' Ball.edgeᶜ = (Set.range l)ᶜ by
    rw [d]
    exact (isCompact_range (v.continuous.comp continuous_subtype_val)).isClosed.isOpen_compl
  ext z
  constructor
  · rintro ⟨x,h,rfl⟩ ⟨y,b⟩
    have d : 1 ≤ squares y.val := (mem_outside v y.val).mp
      (show l y ∈ outsideCell a by rw [b];exact (g.symm x).prop)
    have m : y ∈ Ball.edge := (mem_edge _).mpr ((boundary _).mp (le_antisymm y.prop d))
    have p := (e (g.symm x) y m).mpr b.symm
    rw [g.apply_symm_apply] at p
    exact h (p.symm ▸ m)
  intro n
  have d : z ∈ outsideCell a := by
    rintro ⟨x,h,rfl⟩
    exact n ⟨⟨x,le_of_lt h⟩,rfl⟩
  let x : outsideCell a := ⟨z,d⟩
  exact ⟨g x,fun m => n ⟨g x,((e x (g x) m).mp rfl).symm⟩,
    congrArg Subtype.val (g.symm_apply_apply x)⟩

theorem outside_diameter (v : IsOpenEmbedding a) {K : Set RoundThree}
    (j : ∀ x, a x ∈ K ↔ x ∈ line) (k : Pairs K (Equator : Set RoundThree)) :
    ∃ g : outsideCell a ≃ₜ Ball,
      (∀ z (x : Ball), x ∈ Ball.edge → (g z = x ↔ z.val = a x.val)) ∧
      ∀ z, (g z).val ∈ line ↔ z.val ∈ K := by
  obtain ⟨g,b⟩ := outside_ball v
  obtain ⟨e,d⟩ := k.trans equator_meridian
  obtain ⟨h,i,o,u,m⟩ := outer_line v j
  let f := (Subtype.val : outsideCell a → RoundThree) ∘ g.symm
  have t (p) : (g ∘ h) (1,p) = pt 1 p := by
    rw [Function.comp_apply,u]
    apply (b _ _ ((mem_edge _).mpr ⟨p,rfl⟩)).mpr
    simp [outerSurface,pt,times]
  have z (r p) : (g ∘ h) (r,p) ∈ f ⁻¹' K ↔ (sphere p).val ∈ line := by
    simp only [Set.mem_preimage,Function.comp_apply,f,g.symm_apply_apply]
    exact m _ _
  have s (x) : (e ∘ f) x ∈ meridian ↔ x ∈ f ⁻¹' K := by
    rw [Function.comp_apply,← d,Screen.in_image,e.symm_apply_apply]
    rfl
  have w : IsEmbedding f := IsEmbedding.subtypeVal.comp g.symm.isEmbedding
  obtain ⟨H,p,y⟩ := straighten_diameter (g.isEmbedding.comp i)
    (by rw [Set.image_comp];exact g.isOpenMap _ o) t z (e.isEmbedding.comp w)
    (by rw [Set.image_comp];exact e.isOpenMap _ (outside_open v b)) s
  refine ⟨g.trans H,?_,?_⟩
  · intro l x b'
    rw [Homeomorph.trans_apply,← b _ _ b']
    exact (congrArg (fun y => H (g l) = y) (p x b').symm).to_iff.trans H.injective.eq_iff
  intro l
  simp only [Homeomorph.trans_apply,y,Set.mem_preimage,f,Function.comp_apply,g.symm_apply_apply]

end Jones.Arborescent.Pillow.Geometry.Brown
