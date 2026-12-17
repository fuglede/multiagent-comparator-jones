import ArborescentTopology.FlattenMissing

/-!
# A point of the rear face disjoint from the entire projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

open Winding Diagram

def rear (p : Plane) := times (gauge (p,-1))⁻¹ (p,-1)

theorem rear_cont : Continuous rear := by
  have t : Continuous (fun p : Plane => gauge (p,-1)) := by unfold gauge; fun_prop
  have n : ∀ p : Plane, gauge (p,-1) ≠ 0 :=
    fun p h => neg_ne_zero.mpr one_ne_zero (congrArg Prod.snd (gauge_zero h))
  have b := t.inv₀ n
  exact ((b.mul continuous_fst).prodMk (b.mul continuous_snd)).prodMk
    (b.mul continuous_const)

theorem rear_inj : Function.Injective rear := by
  intro p q e
  have k : (gauge (p,-1))⁻¹ = (gauge (q,-1))⁻¹ :=
    mul_right_cancel₀ (neg_ne_zero.mpr one_ne_zero) (congrArg Prod.snd e)
  have m : (gauge (q,-1))⁻¹ ≠ 0 := inv_ne_zero (fun h =>
    neg_ne_zero.mpr one_ne_zero (congrArg Prod.snd (gauge_zero h)))
  unfold rear at e
  rw [k] at e
  exact Prod.ext (mul_left_cancel₀ m (congrArg (Prod.fst ∘ Prod.fst) e))
    (mul_left_cancel₀ m (congrArg (Prod.snd ∘ Prod.fst) e))

theorem lap_ne {t s : I} (e : lap t = lap s) (h : lap t ≠ lap 0) : t = s := by
  have a : t ≠ 0 := by intro v;exact h (congrArg lap v)
  have b : t ≠ 1 := by intro v;exact h ((congrArg lap v).trans lap_ends.symm)
  by_contra v
  have d := lap_factor (g:=fun x => if x = t then 1 else 0)
    (by simp [Ne.symm a,Ne.symm b]) e
  simp [Ne.symm v] at d

def Avoids (K : Set RoundThree) (p : Plane) := ∀ x ∈ K, view x ≠ rear p

theorem pole (P : Projection K n) (k : IsCircle K) : ∃ p, Avoids K p := by
  obtain ⟨e⟩ := k
  let f := e ∘ lap
  have a := e.surjective.comp lap_onto
  let F (t) := view (f t).val
  have c : Continuous F :=
    P.view_cont.domRestrict.comp (e.continuous.comp lap_cont)
  have b := (Set.finite_of_encard_eq_coe P.count).insert (F 0)
  have j (t s : I) (l : F t = F s) : t = s ∨ F t ∈ Insert.insert (F 0) (doubles view K) := by
    by_cases v : f t = f s
    · have h := e.injective v
      by_cases w : lap t = lap 0
      · right; left; unfold F f; simp [w]
      exact Or.inl (lap_ne h w)
    exact Or.inr (.inr ⟨_,(f t).prop,_,(f s).prop,mt Subtype.ext v,rfl,l.symm⟩)
  obtain ⟨p,h⟩ := missing c rear_cont rear_inj b j
  refine ⟨p,fun x u l => ?_⟩
  obtain ⟨s,m⟩ := a ⟨x,u⟩
  exact h ⟨s,(congrArg (fun y : K => view y.val) m).trans l⟩

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
