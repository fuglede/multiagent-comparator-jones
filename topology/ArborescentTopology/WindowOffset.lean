import ArborescentTopology.GaussInterval

/-!
# Signed offsets of grid visits about their nearest sampled vertex
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

variable {s : Axis} {C : Index N → Space} {ρ : ℝ} {n : ℕ} {k l : Index N}

variable {W V : Set (Index N)} {a : Cell N} {c f : Cell N → Bool} {L : List (Cell N)}

variable {x y z : Cross P S × Bool} {r : ℝ} {a₁ a₂ a₃ : ℤ}

def offset (x : Cross P S × Bool) : ℝ :=
  if x.2 then (late x.1.prop.2.2.2:ℝ) - 1 else early x.1.prop.2.2.1

theorem offset_size (x : Cross P S × Bool) : -(1/2) < offset x ∧ offset x < 1/2 := by
  rcases x with ⟨a,_|_⟩
  · have t := early_spec a.prop.2.2.1
    change -(1/2:ℝ) < (early a.prop.2.2.1:ℝ) ∧ (early a.prop.2.2.1:ℝ) < 1/2
    constructor <;> linarith [t.1,t.2.1]
  have t := late_spec a.prop.2.2.2
  change -(1/2:ℝ) < (late a.prop.2.2.2:ℝ)-1 ∧ (late a.prop.2.2.2:ℝ)-1 < 1/2
  constructor <;> linarith [t.1,t.2.1]

theorem offset_order (h : (a₁:ℝ) + offset x ≤ (a₂:ℝ) + offset y) :
    a₁ ≤ a₂ ∧ (a₁ = a₂ → offset x ≤ offset y) := by
  constructor
  · by_contra v
    have t : (a₂:ℝ)+1 ≤ a₁ := by exact_mod_cast (show a₂+1 ≤ a₁ by omega)
    linarith [(offset_size x).1,(offset_size y).2]
  rintro rfl
  exact le_of_add_le_add_left h

variable [NeZero N]

theorem visit_offset (x : Cross P S × Bool) :
    visit x = shift (loc (atIndex x)) (offset x * width N) := by
  rcases x with ⟨a,_|_⟩
  · rfl
  change shift (loc (add a.val.2 (-1))) _ = shift (loc a.val.2) (((late _:ℝ)-1)*width N)
  rw [loc_add,shift_twice]
  congr 1
  push_cast
  ring

theorem offset_value (e : add i a₁ = atIndex x) :
    visit x = shift (loc i) (((a₁:ℝ) + offset x) * width N) := by
  rw [visit_offset,← e,loc_add,shift_twice,add_mul]

theorem offset_lift (e : visit x = shift (loc i) r) :
    ∃ a : ℤ, add i a = atIndex x ∧ r = ((a:ℝ) + offset x) * width N := by
  obtain ⟨k,t⟩ := index_sub i (atIndex x) (by rw [← (visit_side x).1,e];rfl)
  rw [offset_value t] at e
  obtain ⟨m,u⟩ := phase_iff.mp (add_left_cancel (congrArg Prod.snd e.symm))
  refine ⟨k+N*m,by simpa [add] using t,?_⟩
  push_cast
  linear_combination u - (m:ℝ) * width_mul N

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
