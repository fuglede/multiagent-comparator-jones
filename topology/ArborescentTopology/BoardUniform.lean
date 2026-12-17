import ArborescentTopology.BoardOverlap

/-!
# One radius works for every pair of points on the core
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

variable {x y : ℝ} {z z' : Angle} {p q : Normal} {P : Plane} {h l : ℝ}

theorem uniform_test {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    {y : Y} {P : X → Y → Prop}
    (p : ∀ x, ∀ᶠ v : X × Y in 𝓝 (x,y), P v.1 v.2) : ∀ᶠ v in 𝓝 y, ∀ x, P x v := by
  let W := {v : X × Y | P v.1 v.2}
  have h : (univ : Set X) ×ˢ ({y} : Set Y) ⊆ interior W := by
    rintro ⟨x,b⟩ ⟨_,e⟩
    rw [show b = y from e]
    exact mem_interior_iff_mem_nhds.mpr (p x)
  obtain ⟨_,_,_,k,l,m,g⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    isOpen_interior h
  filter_upwards [k.mem_nhds (m (mem_singleton _))] with v t x
  exact interior_subset (g (show (x,v) ∈ _ ×ˢ _ from ⟨l trivial,t⟩))

def Clear (A : Frame) (u : Visit n → ℝ) (r : ℝ) :=
  ∀ p q : Normal, dist p.2 0 ≤ r → dist q.2 0 ≤ r → Valid A u p q

theorem Board.uniform (v : Board A u s) : ∀ᶠ r in 𝓝 (0:ℝ), Clear A u r := by
  let combine (z : Angle × Angle) (w : Plane × Plane) : Normal × Normal :=
    ((z.1,w.1),(z.2,w.2))
  have g : Continuous (Function.uncurry combine) := by
    unfold Function.uncurry combine
    fun_prop
  have t : ∀ᶠ p : Plane × Plane in 𝓝 0, ∀ z, Valid A u (combine z p).1 (combine z p).2 :=
    uniform_test fun z => (g.tendsto (z,0)).eventually (v.near z.1 z.2)
  obtain ⟨ε,k,b⟩ := Metric.eventually_nhds_iff.mp t
  filter_upwards [gt_mem_nhds k] with r h p q e f
  apply b (y:=(p.2,q.2)) _ (p.1,q.1)
  exact Prod.dist_eq.trans_lt (max_lt (e.trans_lt h) (f.trans_lt h))

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
