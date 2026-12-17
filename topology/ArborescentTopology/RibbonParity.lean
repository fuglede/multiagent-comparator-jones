import ArborescentTopology.CableTransport

/-!
# The two-color sum on a nonempty set of edge names is even
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

def invertColors (ι : Type) : Equiv.Perm (ι → Bool) where
  toFun f i := !(f i)
  invFun f i := !(f i)
  left_inv f := by funext i;simp
  right_inv f := by funext i;simp

theorem cost_not (f : ι → Bool) (g : Gate ι) :
    g.cost 1 (invertColors ι f) = g.cost 1 f := by
  cases g with
  | wire a b => simp [Gate.cost,invertColors,same]
  | crossing s a b u v =>
    change box 1 s (!(f a)) (!(f b)) (!(f u)) (!(f v)) = box 1 s (f a) (f b) (f u) (f v)
    simp [box_eq,cross,same]

theorem cost_integer (f : ι → Bool) (g : Gate ι) : ∃ n : ℤ, g.cost 1 f = n := by
  cases g with
  | wire a b =>
    by_cases h : f a = f b
    · exact ⟨1,by simp [Gate.cost,h,same]⟩
    exact ⟨0,by simp [Gate.cost,h,same]⟩
  | crossing s a b u v =>
    rw [Gate.cost,box_one]
    split
    · cases f u <;> cases f v <;> simp [spin] <;> first | use 1;norm_num;done | use -1;norm_num
    exact ⟨0,by simp⟩

theorem weight_integer (f : ι → Bool) (L : List (Gate ι)) :
    ∃ n : ℤ, weightList 1 f L = n := by
  induction L with
  | nil => exact ⟨1,by simp [weightList]⟩
  | cons g L ih =>
    obtain ⟨n,t⟩ := cost_integer f g
    obtain ⟨m,h⟩ := ih
    refine ⟨n*m,?_⟩
    change g.cost 1 f * weightList 1 f L = _
    rw [t,h,Int.cast_mul]

theorem weight_not (f : ι → Bool) (L : List (Gate ι)) :
    weightList 1 (invertColors ι f) L = weightList 1 f L := by
  exact congrArg List.prod (List.map_congr_left (fun g _ => cost_not f g))

theorem nonunit [Fintype ι] (i : ι) (L : List (Gate ι)) :
    (network ι L).value 1 ≠ 1 := by
  choose v h using fun f => weight_integer f L
  let F (f : ι → Bool) : ℤ := if f i then v f else 0
  have t (f) : weightList 1 f L = (F f:ℝ) + (F (invertColors ι f):ℝ) := by
    have e : invertColors ι f i = !(f i) := rfl
    unfold F
    rw [e]
    cases f i
    · simp [← h,weight_not]
    simp [← h]
  rw [← Network.test _ palette_one,total_network]
  have u := Equiv.sum_comp (invertColors ι) (fun f => (F f:ℝ))
  simp_rw [t]
  rw [Finset.sum_add_distrib,u,← Int.cast_sum,← Int.cast_add]
  intro b
  have g : (∑ f, F f) + (∑ f, F f) = 1 := by exact_mod_cast b
  omega

theorem OpenBand.nonunit (C : OpenBand) : C.positive.value 1 ≠ 1 :=
  Ribbon.nonunit C.ends.a _

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
