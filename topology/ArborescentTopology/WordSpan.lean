import ArborescentTopology.PretzelSweep

/-!
# Comparing consecutive intervals of a braid with a product of tangles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

def axisTime (t : I) := 2*(t:ℝ)-1

theorem axis_inj : Function.Injective axisTime := by
  intro s t e
  unfold axisTime at e
  exact Subtype.ext (by linarith)

theorem axis_bounds (t : I) : -1 ≤ axisTime t ∧ axisTime t ≤ 1 :=
  ⟨by unfold axisTime;linarith [t.prop.1],by unfold axisTime;linarith [t.prop.2]⟩

variable {x y z : ℝ} {a b : I → I}

structure Interval (x y : ℝ) (a : I → I) : Prop where
  cont : Continuous a
  strict : StrictMono a
  left : axisTime (a 0) = x
  right : axisTime (a 1) = y

theorem interval_of_lt (l : -1 ≤ x) (v : x < y) (r : y ≤ 1) : ∃ a, Interval x y a := by
  have k (t : I) : (1+x+t*(y-x))/2 ∈ I := by
    have d := sub_pos.mpr v
    constructor <;> nlinarith [t.prop.1,t.prop.2]
  refine ⟨fun t => ⟨_,k t⟩,⟨by fun_prop,?_,by norm_num [axisTime];ring,by norm_num [axisTime];ring⟩⟩
  intro s t h
  change (1+x+s*(y-x))/2 < (1+x+t*(y-x))/2
  linarith [mul_lt_mul_of_pos_right (show (s:ℝ) < t from h) (sub_pos.mpr v)]

theorem Interval.mem (h : Interval x y a) (t : I) :
    x ≤ axisTime (a t) ∧ axisTime (a t) ≤ y := by
  rw [← h.left,← h.right]
  have k : (a 0:ℝ) ≤ a t := h.strict.monotone bot_le
  have v : (a t:ℝ) ≤ a 1 := h.strict.monotone le_top
  unfold axisTime
  constructor <;> linarith

theorem Interval.stack (u : Interval x y a) (v : Interval y z b) :
    Interval x z (Weave.stack a b) := by
  have e := axis_inj (u.right.trans v.left.symm)
  refine ⟨stack_cont e id u.cont v.cont,?_,by rw [stack_zero e,u.left],by rw [stack_one e,v.right]⟩
  intro s t h
  obtain ⟨i,s,rfl⟩ := scale_onto s
  obtain ⟨j,t,rfl⟩ := scale_onto t
  rw [stack_scale e,stack_scale e]
  have q : ∀ i j, SumBall.scale i s < SumBall.scale j t →
      (bit i:ℝ)+s < (bit j:ℝ)+t := fun _ _ g => (div_lt_div_iff_of_pos_right
        (by norm_num : (0:ℝ)<2)).mp g
  have w := q i j h
  cases i <;> cases j <;> simp [bit] at w
  · exact u.strict (show s.val < t.val from w)
  · rcases (show s ≤ (1:I) from le_top).eq_or_lt with rfl|r
    · change a 1 < b t
      rw [e]
      exact v.strict (show (0:ℝ) < t.val by norm_num at w;exact w)
    exact (u.strict r).trans_le (e.le.trans (v.strict.monotone bot_le))
  · exfalso;linarith [s.prop.1,t.prop.2]
  exact v.strict (show s.val < t.val from w)

variable {N : Type} {f : I → N → Plane} {p q r : N → Plane} {A B : Tangle}

def Span (f : I → N → Plane) (x y : ℝ) (p q : N → Plane) (A : Tangle) :=
  ∃ (a : I → I) (g : I → N → Plane), Interval x y a ∧ Guided (f ∘ a) g ∧
    g 0 = p ∧ g 1 = q ∧ openClass (openBraid g) = A

theorem Span.mul (h : Span f x y p q A) (k : Span f y z q r B) : Span f x z p r (A*B) := by
  obtain ⟨a,g,u,m,g0,g1,rfl⟩ := h
  obtain ⟨b,h,v,n,h0,h1,rfl⟩ := k
  have e := axis_inj (u.right.trans v.left.symm)
  have w := g1.trans h0.symm
  refine ⟨_,_,u.stack v,?_,(stack_zero w).trans g0,(stack_one w).trans h1,?_⟩
  · have j := congrArg f e
    have t : f ∘ stack a b = stack (f ∘ a) (f ∘ b) := by
      funext t
      obtain ⟨i,t,rfl⟩ := scale_onto t
      rw [Function.comp_apply,stack_scale e,
        stack_scale (f := f ∘ a) (g := f ∘ b) j]
      cases i <;> rfl
    rw [t]
    exact m.stack n j w
  rw [stack_open w,class_join]

theorem single_span {g : I → N → Plane} {w : N → ℝ}
    (l : -1 ≤ x) (v : x < y) (r : y ≤ 1) (u : Moving f) (j : Moving g)
    (inj : Function.Injective w) (k : Priority w g)
    (left : ∀ t, axisTime t = x → SameOrder (f t) (g 0))
    (right : ∀ t, axisTime t = y → SameOrder (f t) (g 1))
    (mid : ∀ t, x ≤ axisTime t → axisTime t ≤ y → ∀ i j, i ≠ j →
      (f t i).1 = (f t j).1 → Ordered (f t i).2 (f t j).2 (w i) (w j)) :
    Span f x y (g 0) (g 1) (openClass (openBraid g)) := by
  obtain ⟨a,h⟩ := interval_of_lt l v r
  exact ⟨a,g,h,guided inj (fun i => (u i).comp h.cont) j
    (fun t => mid _ (h.mem t).1 (h.mem t).2) k
    (left _ h.left) (right _ h.right),rfl,rfl,rfl⟩

theorem Span.full [Finite N] (h : Span f (-1) 1 (f 0) (f 1) A)
    (l : ∀ i, (f 0 i).2 = 0) (r : ∀ i, (f 1 i).2 = 0) :
    openClass (openBraid f) = A := by
  obtain ⟨a,g,u,m,g0,g1,rfl⟩ := h
  have a0 := axis_inj (u.left.trans (show -1 = axisTime 0 by norm_num [axisTime]))
  have a1 := axis_inj (u.right.trans (show 1 = axisTime 1 by norm_num [axisTime]))
  have j := m.fixed (by rw [Function.comp_apply,a0,g0]) (by rw [Function.comp_apply,a1,g1])
    (by intro i;rw [Function.comp_apply,a0,l]) (by intro i;rw [Function.comp_apply,a1,r])
  apply open_iff.mpr
  refine Ball.Relative.trans (B := openBraid (f ∘ a)) ?_ j.strands
  obtain ⟨H,d,n⟩ := SumBall.retime a u.cont u.strict.injective a0 a1
  refine Ball.Relative.symm (Ball.Relative.of_fixed H d ?_)
  rw [open_range,open_range]
  ext w
  constructor
  · rintro ⟨_,⟨t,i,rfl⟩,rfl⟩
    exact ⟨a t,i,(n _ _).symm⟩
  rintro ⟨t,i,rfl⟩
  obtain ⟨s,rfl⟩ := interval_surjective a u.cont a0 a1 t
  exact ⟨_,⟨s,i,rfl⟩,n _ _⟩

end Jones.Arborescent.Pillow.Geometry.Weave
