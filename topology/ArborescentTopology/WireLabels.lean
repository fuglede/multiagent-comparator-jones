import ArborescentTopology.GridReduction

/-!
# When a labeling identifies exactly the ends joined by wires
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

open Sum

variable {ι κ μ ν : Type}

variable {A B : List (Gate ι)} {r : ι → κ} {a b : ι}

def Tied (A : List (Gate ι)) (r : ι → κ) := ∀ a b, Gate.wire a b ∈ A → r a = r b

theorem Tied.nil (r : ι → κ) : Tied [] r := fun _ _ h => (List.not_mem_nil h).elim

theorem Tied.append : Tied (A ++ B) r ↔ Tied A r ∧ Tied B r := by
  constructor
  · intro h
    exact ⟨fun _ _ g => h _ _ (List.mem_append_left _ g),
      fun _ _ g => h _ _ (List.mem_append_right _ g)⟩
  rintro ⟨p,q⟩ a b h
  exact (List.mem_append.mp h).elim (p a b) (q a b)

theorem Tied.one : Tied [.wire a b] r ↔ r a = r b := by
  constructor
  · exact fun h => h _ _ (.head _)
  intro w x y h
  simp at h
  rw [h.1,h.2,w]

theorem Tied.wire_cons : Tied (.wire a b :: A) r ↔ r a = r b ∧ Tied A r := by
  change Tied ([.wire a b] ++ A) r ↔ _
  rw [Tied.append,Tied.one]

theorem Tied.cross_cons {s : Bool} {c d : ι} : Tied (.crossing s a b c d :: A) r ↔ Tied A r := by
  simp [Tied]

theorem Tied.flat {α : Type} {L : List α} {f : α → List (Gate ι)} :
    Tied (L.flatMap f) r ↔ ∀ i ∈ L, Tied (f i) r := by
  constructor
  · exact fun h i a x y w => h x y (List.mem_flatMap.mpr ⟨i,a,w⟩)
  intro h x y w
  obtain ⟨i,a,t⟩ := List.mem_flatMap.mp w
  exact h i a x y t

theorem Tied.map_iff {e : ι → μ} {g : μ → κ} :
    Tied (A.map (Gate.map e)) g ↔ Tied A (g ∘ e) := by
  constructor
  · exact fun h x y t => h _ _ (List.mem_map.mpr ⟨_,t,rfl⟩)
  intro h a b t
  obtain ⟨w,p,q⟩ := List.mem_map.mp t
  cases w with
  | crossing => contradiction
  | wire x y =>
    obtain ⟨rfl,rfl⟩ := Gate.wire.inj q
    exact h x y p

structure WireLabels (A : List (Gate ι)) (r : ι → κ) : Prop where
  onto : Function.Surjective r
  tied : Tied A r
  exact_fibers : ∀ {μ : Type} (g : ι → μ), Tied A g → ∀ x y, r x = r y → g x = g y

theorem WireLabels.drop {e : ι → μ} {t : μ → κ} (w : WireLabels (.wire a b :: A) r)
    (s : Function.Surjective e) (j : e a = e b) (f : t ∘ e = r) :
    WireLabels (A.map (Gate.map e)) t := by
  subst r
  refine ⟨w.onto.of_comp, Tied.map_iff.mpr (Tied.wire_cons.mp w.tied).2,?_⟩
  intro ν g h x y q
  obtain ⟨u,rfl⟩ := s x
  obtain ⟨v,rfl⟩ := s y
  exact w.exact_fibers (g ∘ e) (Tied.wire_cons.mpr ⟨congrArg g j,Tied.map_iff.mp h⟩) u v q

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
