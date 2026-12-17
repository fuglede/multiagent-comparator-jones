import ArborescentTopology.JoinContact

/-!
# The complement of an open chart ball with prescribed boundary values
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball

def outsideCell (a : Space → RoundThree) :=
  (a '' {x : Space | squares x < 1})ᶜ

variable {a : Space → RoundThree}

theorem mem_outside (v : IsOpenEmbedding a) (x : Space) :
    a x ∈ outsideCell a ↔ 1 ≤ squares x := by
  change a x ∉ a '' {x : Space | squares x < 1} ↔ _
  simp [Set.mem_image,v.injective.eq_iff]

def outerSurface (v : IsOpenEmbedding a) (p : Boundary) : outsideCell a :=
  ⟨a (sphere p).val,(mem_outside v _).mpr (sphere p).prop.ge⟩

theorem outer_collar (v : IsOpenEmbedding a) : CollaredSide (outerSurface v) := by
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
    norm_num [h,times,outerSurface])⟩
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

theorem outside_ball (v : IsOpenEmbedding a) :
    ∃ g : outsideCell a ≃ₜ Ball, ∀ z (x : Ball), x ∈ Ball.edge → (g z = x ↔ z.val = a x.val) := by
  have := Charts.round_manifold.compact
  have u : CompactSpace (outsideCell a) := isCompact_iff_compactSpace.mp
    (v.isOpenMap _ (isOpen_lt (show Continuous squares by unfold squares;fun_prop)
      (continuous_const (y := (1:ℝ))))).isClosed_compl.isCompact
  have e : Subtype.val '' (Set.range (outerSurface v))ᶜ =
      (Set.range (a ∘ (Subtype.val : Ball → Space)))ᶜ := by
    ext z
    constructor
    · rintro ⟨y,h,rfl⟩ ⟨x,b⟩
      have l : 1 ≤ squares x.val := (mem_outside v x.val).mp
        (show a x.val ∈ outsideCell a by change (a ∘ Subtype.val) x ∈ _;rw [b];exact y.prop)
      obtain ⟨p,rfl⟩ := (boundary _).mp (le_antisymm x.prop l)
      exact h ⟨p,Subtype.ext (by simpa [pt,times,outerSurface] using b)⟩
    intro n
    have d : z ∈ outsideCell a := by
      rintro ⟨x,h,rfl⟩
      exact n ⟨⟨x,le_of_lt h⟩,rfl⟩
    refine ⟨⟨z,d⟩,?_,rfl⟩
    rintro ⟨p,b⟩
    exact n ⟨⟨(sphere p).val,(sphere p).prop.le⟩,congrArg Subtype.val b⟩
  obtain ⟨g,k⟩ := (outer_collar v).ball IsEmbedding.subtypeVal (by
    rw [e];exact (isCompact_range (v.continuous.comp continuous_subtype_val)).isClosed.isOpen_compl)
  refine ⟨g,fun z x m => ?_⟩
  obtain ⟨p,rfl⟩ := (mem_edge _).mp m
  rw [← k p,g.injective.eq_iff,k p,← Subtype.val_inj]
  simp [outerSurface,pt,times]

end Jones.Arborescent.Pillow.Geometry.Brown
