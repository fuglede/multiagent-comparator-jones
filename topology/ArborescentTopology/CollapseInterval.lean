import ArborescentTopology.RectangleLeaf

/-!
# Compressing an interval toward a specified point with bounded support
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

variable {a b c l r : ℝ}

theorem flatten_interval (s : l < a) (h : c ∈ Icc a b) (t : b < r) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ (∀ x ∈ Icc a b, f x = c) ∧
      (∀ x ∉ Ioo l r, f x = x) ∧ ∀ x, f x ∈ uIcc x c := by
  obtain ⟨p,q⟩ := h
  let m := (c-l) / (a-l)
  let n := (r-c) / (r-b)
  have w : 1 ≤ m := (one_le_div (sub_pos.mpr s)).mpr (by linarith)
  have z : 1 ≤ n := (one_le_div (sub_pos.mpr t)).mpr (by linarith)
  let L (x) := l + m*(x-l)
  let R (x) := r + n*(x-r)
  have i : Monotone L := fun x y d => add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right d l) (by linarith : 0 ≤ m)) _
  have j : Monotone R := fun x y d => add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right d r) (by linarith : 0 ≤ n)) _
  have y : L a = c := by unfold L m;rw [div_mul_cancel₀ _ (sub_pos.mpr s).ne'];ring
  have v : R b = c := by
    unfold R n
    rw [show b-r = -(r-b) by ring,mul_neg,div_mul_cancel₀ _ (sub_pos.mpr t).ne']
    ring
  let f (x) := max (min x (R x)) (min c (max x (L x)))
  refine ⟨f,by unfold f R L;fun_prop,fun _ _ d => max_le_max (min_le_min d (j d))
    (min_le_min le_rfl (max_le_max d (i d))),?_,?_,?_⟩
  · intro x e
    have d := i e.1
    have g := j e.2
    rw [y] at d
    rw [v] at g
    simp only [f,min_def,max_def]
    grind
  · intro x e
    by_cases h : x ≤ l
    · have k : L x ≤ x := by unfold L;nlinarith
      simp only [f,min_def,max_def]
      grind
    have g : r ≤ x := by by_contra! i;exact e ⟨not_le.mp h,i⟩
    have k : x ≤ R x := by unfold R;nlinarith
    simp only [f,min_def,max_def]
    grind
  intro x
  simp only [mem_uIcc,f,min_def,max_def]
  grind

theorem interpolate_interval (s : l < a) (h : c ∈ Icc a b) (t : b < r)
    {V : Set ℝ} (o : IsOpen V) (m : c ∈ V) :
    ∃ f : ℝ → ℝ → ℝ, Continuous (fun z : ℝ × ℝ => f z.1 z.2) ∧
      (∀ t ∈ I, StrictMono (f t)) ∧ (∀ x ∈ Icc a b, f 1 x ∈ V) ∧
      (∀ t x, x ∉ Ioo l r → f t x = x) ∧ (∀ x, f 0 x = x) ∧
      ∀ t ∈ I, ∀ x, f t x ∈ uIcc x c := by
  obtain ⟨f,d,p,q,u,z⟩ := flatten_interval s h t
  let G (z : ℝ × ℝ) := z.2 + z.1 * (f z.2 - z.2)
  have e : Continuous G := by unfold G;fun_prop
  have k : ({1} : Set ℝ) ×ˢ Icc a b ⊆ G ⁻¹' V := by
    rintro ⟨y,x⟩ ⟨w,i⟩
    change y = 1 at w
    change x+y*(f x-x) ∈ V
    simpa [w,q x i] using m
  obtain ⟨_,_,v,_,b',a',l⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (o.preimage e) k
  obtain ⟨t,t',⟨A,D⟩,B⟩ := mem_nhds_iff_exists_Ioo_subset.mp (v.mem_nhds (b' rfl))
  obtain ⟨y,h',g⟩ := exists_between (max_lt A zero_lt_one)
  have j := lt_of_le_of_lt (le_max_right _ _) h'
  have w (x) (i : x ∈ I) : 0 ≤ y*x ∧ y*x < 1 :=
    ⟨mul_nonneg j.le i.1,(mul_le_of_le_one_right j.le i.2).trans_lt g⟩
  refine ⟨fun t x => G (y*t,x),e.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd),
    ?_,?_,?_,?_,?_⟩
  · intro r hr x z m
    change x + y*r*(f x-x) < z + y*r*(f z-z)
    nlinarith [mul_le_mul_of_nonneg_left (p m.le) (w r hr).1,(w r hr).2]
  · intro x i
    exact l ⟨B (show y*1 ∈ Ioo t t' by rw [mul_one];exact ⟨(le_max_left _ _).trans_lt h',g.trans D⟩),a' i⟩
  · intro t x n
    simp [G,u x n]
  · intro x
    simp [G]
  intro t i x
  rcases le_total x c with b|b
  · have h := z x
    rw [uIcc_of_le b] at h ⊢
    change x+y*t*(f x-x) ∈ _
    constructor <;> nlinarith [h.1,h.2,(w t i).1,(w t i).2]
  have h := z x
  rw [uIcc_of_ge b] at h ⊢
  change x+y*t*(f x-x) ∈ _
  constructor <;> nlinarith [h.1,h.2,(w t i).1,(w t i).2]

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
