import ArborescentTopology.CableClockNext

/-!
# Source markers for all the squares and the twisting region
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

variable {n m : ℕ}

open Patch CircuitOrder

open Cabling Cabling.Twists

variable {R : Route n} {u : Visit n → ℝ} {a d r : ℝ} {c : Fin (m+1) → ℝ}

variable {i j : Visit n} {b e : Bool}

variable {s : Fin n → Bool} {t : Fin (m+1) → Bool} {A : Frame} {w : Space}

def marksAt (u : Visit n → ℝ) (r : ℝ) (c : Fin (m+1) → ℝ) (i : Event n m × Bool) :=
  strandAt (copy i) (instant u r c (position i))

theorem Timing.inj (p : Timing R u r c a d) : Function.Injective (marksAt u r c) := by
  intro i j h
  have v : copy i = copy j := congrArg Prod.fst h
  have l := congrArg Prod.snd h
  simp only [marksAt,strandAt,v] at l
  have y := (turnBack (copy j)).injective l
  have t := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(2:ℝ)) (a:=0)
    (by simpa using p.range (position i)) (by simpa using p.range (position j))).mp y
  exact lookup.injective (Prod.ext (p.unique t) v)

theorem Timing.order (p : Timing R u r c a d) : InOrder R (marksAt u r c) := by
  intro b
  have h : times (marksAt u r c) b = phase ∘ instant u r c := by
    funext j
    have e : position (encounter (j,b)) = j := congrArg Prod.fst (lookup.apply_symm_apply (j,b))
    simp only [times,marksAt,strandAt,owner_at,e,Function.comp_apply]
    cases b <;> simp [turnBack]
  rw [h]
  exact p.next

def axes (t : Fin (m+1) → Bool) : Event n m → Bool
  | inl _ => true
  | inr j => !(rowCopy t j)

def Timing.plan (p : Timing R u r c a d) (s : Fin n → Bool) (t : Fin (m+1) → Bool) :
    Sampling.Plan (Event n m) where
  atMark := marksAt u r c ∘ Sampling.sides (axes t)
  inj := p.inj.comp (Sampling.sides _).injective
  east := Sum.elim (fun y => !y.2.1) (fun j => !(rowCopy t j))
  north := Sum.elim (fun y => !y.2.2) (fun j => rowCopy t j)
  over := Sum.elim (fun y => s y.1) (fun j => !(t j))

theorem Timing.places (p : Timing R u r c a d) (s t) :
    Places (p.plan s t) (marksAt u r c) (axes t) := by
  refine ⟨rfl,fun _ => rfl,fun b i => ?_⟩
  simp [Sampling.Plan.positive,diag,plan,axes]

theorem Timing.signs (p : Timing R u r c a d) (s t) :
    (p.plan s t).signAt = twistSigns s t := by
  funext v
  rcases v with ⟨i,b,e⟩|j
  · simp only [Sampling.Plan.signAt,Sampling.Plan.positive,plan,Sum.elim_inl,twistSigns]
    cases b <;> cases e <;> cases s i <;> rfl
  simp only [Sampling.Plan.signAt,Sampling.Plan.positive,plan,Sum.elim_inr,twistSigns]
  simp

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
