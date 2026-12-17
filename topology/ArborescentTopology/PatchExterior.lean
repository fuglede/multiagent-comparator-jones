import ArborescentTopology.RowBoundary

/-!
# Replacing a patch inside a fixed set of edge names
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

open Model.Part

def Uses (p : ι → Prop) (A : List (Gate ι)) := ∃ L : List (Gate (Subtype p)),
  L.map (Gate.map Subtype.val) = A

theorem Uses.nil (p : ι → Prop) : Uses p [] := ⟨[],rfl⟩

theorem Uses.wire {p : ι → Prop} {a b} (ha : p a) (hb : p b) : Uses p [.wire a b] :=
  ⟨[.wire ⟨a,ha⟩ ⟨b,hb⟩],rfl⟩

theorem Uses.append {p : ι → Prop} {A B} (a : Uses p A) (b : Uses p B) : Uses p (A ++ B) := by
  obtain ⟨L,rfl⟩ := a
  obtain ⟨M,rfl⟩ := b
  exact ⟨L ++ M,List.map_append⟩

theorem Uses.tile {p : ι → Prop} {a b c d} (ha : p a) (hb : p b) (hc : p c) (hd : p d)
    (A : Strip.Tile) : Uses p (A.draw a b c d) :=
  ⟨A.draw ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩,Strip.Tile.draw_map ..⟩

theorem Uses.bridge {p : ι → Prop} {a b c d} (ha : p a) (hb : p b) (hc : p c) (hd : p d)
    (V : Strip.Bridge) : Uses p (V.draw a b c d) :=
  ⟨V.draw ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩,Strip.Bridge.draw_map ..⟩

def Outside (m : κ → ι) (a : ι) := ∀ j, m j ≠ a

def named {m : κ → ι} (h : Function.Injective m) : Subtype (Outside m) ⊕ κ ≃ ι :=
  Equiv.ofBijective (Sum.elim Subtype.val m) (by
    constructor
    · rintro (a|a) (b|b) e
      · exact congrArg inl (Subtype.ext e)
      · exact (a.prop b e.symm).elim
      · exact (b.prop a e).elim
      exact congrArg inr (h e)
    intro a
    by_cases w : Outside m a
    · exact ⟨inl ⟨a,w⟩,rfl⟩
    unfold Outside at w
    push Not at w
    obtain ⟨b,hb⟩ := w
    exact ⟨inr b,hb⟩)

theorem named_patch [Fintype ι] {m : Fin n → ι} (h : Function.Injective m)
    (A : PatchList (Subtype (Outside m)) n) (L : List (Gate (Subtype (Outside m)))) :
    Move ((patch A).enclose id L) (network ι (A.map (Gate.map (named h)) ++
      L.map (Gate.map Subtype.val))) := by
  unfold enclose patch
  refine Move.rename (named h) ?_
  simp only [List.map_append,map_comp]
  have e : named h ∘ Sum.map id id = named h := by funext a;cases a <;> rfl
  rw [e]
  exact .refl _

theorem Same.replace [Fintype ι] {m : Fin n → ι} (h : Function.Injective m)
    {A B : PatchList (Subtype (Outside m)) n} (w : Same (patch A) (patch B))
    {L : List (Gate ι)} (p : Uses (Outside m) L) :
    Move (network ι (A.map (Gate.map (named h)) ++ L))
      (network ι (B.map (Gate.map (named h)) ++ L)) := by
  obtain ⟨R,rfl⟩ := p
  exact .trans (.symm (named_patch h A R)) (.trans (w.run id R) (named_patch h B R))

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
