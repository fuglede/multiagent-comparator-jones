import ArborescentTopology.OpenPage

/-!
# Collision-free straight slides of systems of strands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

variable {N : Type} {loop : Bool} {f g : I → N → Plane}

def mix (s : I) (x y : ℝ) := (1 - (s:ℝ))*x + s*y

def between (s : I) (a b : Plane) := (mix s a.1 b.1,mix s a.2 b.2)

def Ordered (x y z w : ℝ) := x < y ∧ z < w ∨ y < x ∧ w < z

variable {x y z w : ℝ}

theorem mix_lt (s : I) (h : x < y) (k : z < w) : mix s x z < mix s y w := by
  unfold mix
  rcases s.prop.1.eq_or_lt with e|e
  · simpa only [← e,sub_zero,one_mul,zero_mul,add_zero] using h
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr s.prop.2))
    (mul_lt_mul_of_pos_left k e)

theorem Ordered.ne (a : Ordered x y z w) (s : I) : mix s x z ≠ mix s y w := by
  rcases a with ⟨h,k⟩|⟨h,k⟩
  · exact (mix_lt s h k).ne
  exact (mix_lt s h k).ne'

theorem Ordered.self (a : x ≠ y) : Ordered x y x y :=
  (lt_or_gt_of_ne a).imp (fun j => ⟨j,j⟩) (fun j => ⟨j,j⟩)

theorem Ordered.swap (a : Ordered x y z w) : Ordered z w x y := by unfold Ordered at *;tauto

def Safe (f g : I → N → Plane) := ∀ t i j, i ≠ j →
  Ordered (f t i).1 (f t j).1 (g t i).1 (g t j).1 ∨
  Ordered (f t i).2 (f t j).2 (g t i).2 (g t j).2

def Moving (f : I → N → Plane) := ∀ i, Continuous fun t => f t i

theorem Safe.extend [Finite N] (k : Safe f g) (a : Moving f) (b : Moving g) (e : Ends loop f g) :
    Carries loop (pattern f) (pattern g) := by
  let H (s t : I) (i : N) := between s (f t i) (g t i)
  have l : H 0 = f := by funext t i;simp [H,between,mix]
  have r : H 1 = g := by funext t i;simp [H,between,mix]
  suffices v : Carries loop (pattern (H 0)) (pattern (H 1)) by rwa [l,r] at v
  apply deformation
  · intro i
    have d := (a i).comp (continuous_snd (X := I))
    have w := (b i).comp (continuous_snd (X := I))
    unfold H between mix
    exact (((continuous_const.sub continuous_fst.subtype_val).mul d.fst).add
      (continuous_fst.subtype_val.mul w.fst)).prodMk
      (((continuous_const.sub continuous_fst.subtype_val).mul d.snd).add
        (continuous_fst.subtype_val.mul w.snd))
  · intro s t i j h
    by_contra v
    rcases k t i j v with o|o
    · exact o.ne s (congrArg Prod.fst h)
    exact o.ne s (congrArg Prod.snd h)
  intro s u
  constructor
  · intro q t h
    funext i
    have p (s : I) (x : ℝ) : mix s x x = x := by unfold mix;ring
    simp only [H,e.fixed q t h,between,p]
  intro q
  obtain ⟨m,c,d⟩ := e.perm q
  exact ⟨m,by funext i;simp only [H,c,d,Function.comp_apply],
    by funext i;simp only [H,c,d,Function.comp_apply]⟩

end Jones.Arborescent.Pillow.Geometry.Weave
