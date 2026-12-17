import ArborescentTopology.BendGerm

/-!
# Local straightening by ambient isotopy with fixed crossing data
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

open ExitOrder

variable {α : Type} {z : α → Angle} {o : α → Bool} {x : Plane}
    {d r u v : ℝ} {a : Angle} {i j : α} {b c : Bool}

variable {D : α × Bool → Plane} {T : α × Bool → ℝ} {B : α × Bool → ℝ → Plane}

structure Site (F : Angle → Space) (m : Visit n → Angle) (s : Fin n → Bool)
    (x : Plane) (z : α → Angle) (o : α → Bool) : Prop where
  marked : Marked F m s
  distinct : Function.Injective z
  levels : Function.Injective o
  order : ∀ i k, z i = m k → o i = upper s k
  fiber : ∀ a, (F a).1 = x ↔ a ∈ range z

theorem Site.redraw [Finite α] (p : Site F m s x z o) (L : α → Plane)
    (h : ∀ k : α × Bool, D k = sign k.2 • L k.1)
    (t : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ T B,
      ExitOrder.Star x (ExitOrder.along F z) D d r T B) :
    ∃ G, Marked G m s ∧ Ambient (knot F) (knot G) ∧ (∀ i, LinearAt G (z i) (L i)) ∧
      ∀ k, m k ∉ range z → Unchanged F G (m k) := by
  obtain ⟨d,w,y⟩ := ((windows p.distinct m).and t).exists
  obtain ⟨r,k,T,B,b⟩ := ((w.diamond p.marked.cont (fun a => (p.fiber a).mp)).and y).exists
  obtain ⟨G,f⟩ := draw w p.marked.cont b (fun i => (p.fiber _).mpr ⟨i,rfl⟩) k
  have g := f.marked w p.marked
  exact ⟨G,g,w.isotope p.marked g p.levels p.order
    (fun _ u => congrArg Prod.fst (f.fixed _ u).symm),fun i => f.straight w i _ (fun b =>
      h (i,b)),f.other w⟩

theorem solo (p : Marked F m s) (h : a ∉ range m) :
    ∃ G, Marked G m s ∧ Ambient (knot F) (knot G) ∧ LinearAt G a (1,1) ∧
      ∀ k, Unchanged F G (m k) := by
  let z (_ : Unit) := a
  have j : Site F m s (F a).1 z (fun _ => true) := by
    refine ⟨p,Function.injective_of_subsingleton _,Function.injective_of_subsingleton _,
      fun i k e => (h ⟨k,e.symm⟩).elim,fun v => ⟨fun g => ?_,?_⟩⟩
    · rcases p.fibers _ _ g with e|⟨k,⟨_,e⟩|⟨_,e⟩⟩
      · exact ⟨(),e.symm⟩
      · exact (h ⟨_,e.symm⟩).elim
      exact (h ⟨_,e.symm⟩).elim
    rintro ⟨i,rfl⟩
    rfl
  have t : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ T B,
      ExitOrder.Star (F a).1 (ExitOrder.along F z) ExitOrder.diagonal d r T B := by
    filter_upwards [free_simple p h,self_mem_nhdsWithin] with d l k
    exact simple_star p.cont l k
  obtain ⟨G,q,y,f,v⟩ := j.redraw (fun _ => (1,1))
    (fun k => by ext <;> simp [ExitOrder.diagonal]) t
  exact ⟨G,q,y,f (),fun k => v k (by rintro ⟨_,e⟩;exact h ⟨k,e.symm⟩)⟩

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
