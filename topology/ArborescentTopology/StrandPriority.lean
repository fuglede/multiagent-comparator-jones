import ArborescentTopology.HeightSlide

/-!
# Blocks in which the strands have a common order of passage
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

variable {N : Type} {f g : I → N → Plane}

structure Guide (f g : I → N → Plane) (h : I → N → ℝ) : Prop where
  left : Moving f
  right : Moving g
  cont : ∀ i, Continuous fun t => h t i
  over : Over f h
  final : Over g h
  distinct : ∀ t i j, i ≠ j → Ordered (f t i).1 (f t j).1 (g t i).1 (g t j).1 ∨ h t i ≠ h t j
  zero : h 0 = 0
  one : h 1 = 0

def Guided (f g : I → N → Plane) := ∃ h, Guide f g h

def Priority (w : N → ℝ) (f : I → N → Plane) :=
  Over f (fun _ => w)

def SameOrder (x y : N → Plane) := ∀ i j, i ≠ j →
  Ordered (x i).1 (x j).1 (y i).1 (y j).1

def bumpWeight (w : N → ℝ) (t : I) (i : N) := (t.val*(1-t.val)) * w i

theorem interior_time {t : I} (a : t ≠ 0) (b : t ≠ 1) : 0 < (t:ℝ)*(1-(t:ℝ)) :=
  mul_pos (lt_of_le_of_ne t.prop.1 (Ne.symm (unitInterval.coe_ne_zero.mpr a)))
    (sub_pos.mpr (lt_of_le_of_ne t.prop.2 (fun e => b (Subtype.ext e))))

theorem Priority.bump {w : N → ℝ} (p : Priority w f)
    (a : Function.Injective fun i => (f 0 i).1) (b : Function.Injective fun i => (f 1 i).1) :
    Over f (bumpWeight w) := by
  intro t i j n e
  have v := interior_time (t := t) (by rintro rfl;exact n (a e)) (by rintro rfl;exact n (b e))
  exact (p t i j n e).imp (fun ⟨u,l⟩ => ⟨u,mul_lt_mul_of_pos_left l v⟩)
    (fun ⟨u,l⟩ => ⟨u,mul_lt_mul_of_pos_left l v⟩)

theorem SameOrder.left {x y : N → Plane} (k : SameOrder x y) :
    Function.Injective fun i => (x i).1 := by
  intro i j e
  by_contra v
  rcases k i j v with h|h
  · exact h.1.ne e
  exact h.1.ne' e

theorem SameOrder.symm {x y : N → Plane} (k : SameOrder x y) : SameOrder y x :=
  fun i j n => (k i j n).swap

theorem SameOrder.refl {x : N → Plane} (a : Function.Injective fun i => (x i).1) :
    SameOrder x x := fun _ _ n => .self (a.ne n)

theorem guided {w : N → ℝ} (inj : Function.Injective w)
    (u : Moving f) (v : Moving g) (p : Priority w f) (q : Priority w g)
    (a : SameOrder (f 0) (g 0)) (b : SameOrder (f 1) (g 1)) : Guided f g := by
  refine ⟨bumpWeight w,u,v,fun i => ?_,p.bump a.left b.left,q.bump a.symm.left b.symm.left,
    ?_,by funext i;simp [bumpWeight],by funext i;simp [bumpWeight]⟩
  · unfold bumpWeight
    fun_prop
  intro t i j n
  by_cases k : t = 0
  · exact .inl (k ▸ a i j n)
  by_cases l : t = 1
  · exact .inl (l ▸ b i j n)
  exact .inr (fun h => n (inj (mul_left_cancel₀ (interior_time k l).ne' h)))

theorem Guided.closed [Finite N] (a : Guided f g) (e : Equiv.Perm N)
    (l : f 1 = f 0 ∘ e) (r : g 1 = g 0 ∘ e) : Carries true (pattern f) (pattern g) := by
  obtain ⟨h,p⟩ := a
  have k : Level true f g h :=
    ⟨p.cont,p.over,p.final,p.distinct,by simp,fun _ => ⟨e,l,r,by rw [p.one,p.zero];rfl⟩⟩
  exact k.extend p.left p.right

theorem Guided.fixed [Finite N] (a : Guided f g) (l : f 0 = g 0) (r : f 1 = g 1)
    (s : ∀ i, (f 0 i).2 = 0) (t : ∀ i, (f 1 i).2 = 0) :
    Carries false (pattern f) (pattern g) := by
  obtain ⟨h,p⟩ := a
  have k : Level false f g h := by
    refine ⟨p.cont,p.over,p.final,p.distinct,?_,by simp⟩
    rintro _ _ (rfl|rfl)
    · exact ⟨l,fun i => by rw [p.zero,s];rfl⟩
    exact ⟨r,fun i => by rw [p.one,t];rfl⟩
  exact k.extend p.left p.right

end Jones.Arborescent.Pillow.Geometry.Weave
