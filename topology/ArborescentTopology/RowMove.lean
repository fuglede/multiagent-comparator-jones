import ArborescentTopology.PatchExterior

/-!
# Applying a local exchange to one row of a larger network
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

namespace Strip

structure Lane (ι : Type) where
  l : ι
  r : ι
  m : Fin 6 → ι
  A : Tile
  B : Tile
  C : Tile
  D : Tile

def Lane.bot (x : Lane ι) := (x.m 3,x.m 4)

def Lane.top (x : Lane ι) := (x.m 1,x.m 2)

def seam (U : Bridge) (p q : ι × ι) := U.draw p.1 p.2 q.1 q.2

def Lane.draw (x : Lane ι) (after : Bool) :=
  [Gate.wire (x.m 0) (x.m 5)] ++
    (endAt after x.A x.C).draw x.l (x.m 0) (endAt after (x.m 3) (x.m 4))
      (endAt after (x.m 1) (x.m 2)) ++
    (endAt after x.B x.D).draw (x.m 5) x.r (endAt after (x.m 4) (x.m 3))
      (endAt after (x.m 2) (x.m 1))

def Lane.Valid (x : Lane ι) (V U : Bridge) := ∀ α : Type, Slide α x.A x.B x.C x.D V U

def Both (p : ι → Prop) (q : ι × ι) := p q.1 ∧ p q.2

def Lane.External (x : Lane ι) (p : ι → Prop) := p x.l ∧ p x.r ∧ ∀ i, p (x.m i)

variable {x : Lane ι} {V U : Bridge} {p q : ι × ι} {L : List (Gate ι)}

theorem map_panel (after : Bool) (A B : Tile) (V U : Bridge)
    (l r a b c d : ι) (f : ι ⊕ Fin 6 → κ) :
    (panel after A B V U l r a b c d).map (Gate.map f) =
      border after A B V U (f (inl l)) (f (inl r)) (f (inl a)) (f (inl b))
        (f (inl c)) (f (inl d)) (f (inr 0)) (f (inr 5)) (f (inr 1)) (f (inr 2))
          (f (inr 3)) (f (inr 4)) := by
  simp only [panel,border,List.map_append,List.map_cons,List.map_nil,Gate.map,
    Bridge.draw_map,Tile.draw_map]
  cases after <;> rfl

theorem row_perm (x : Lane ι) (V U : Bridge) (after : Bool) (p q : ι × ι) :
    (border after (endAt after x.A x.C) (endAt after x.B x.D) V U x.l x.r p.1 p.2 q.1 q.2
        (x.m 0) (x.m 5) (x.m 1) (x.m 2) (x.m 3) (x.m 4)).Perm
      (seam V p x.bot ++ x.draw after ++ seam U x.top q) := by
  have h (w v u a b : List (Gate ι)) :
      (w ++ v ++ u ++ a ++ b).Perm (v ++ (w ++ a ++ b) ++ u) := by
    refine List.Perm.trans (((List.perm_append_comm.append_right _).append_right _).append_right _) ?_
    have t := (List.perm_append_comm (l₁:=u) (l₂:=a ++ b)).append_left (v ++ w)
    simpa only [List.append_assoc] using t
  exact h _ _ _ _ _

theorem Lane.Valid.move [Fintype ι] (g : x.Valid V U) (t : Function.Injective x.m)
    (l : Outside x.m x.l) (r : Outside x.m x.r) (a : Both (Outside x.m) p)
    (b : Both (Outside x.m) q) (e : Uses (Outside x.m) L) :
    Move (network ι (seam .straight p x.bot ++ x.draw false ++ seam U x.top q ++ L))
      (network ι (seam V p x.bot ++ x.draw true ++ seam .straight x.top q ++ L)) := by
  have v := Same.replace t ((g _).panel_same ⟨_,l⟩ ⟨_,r⟩ ⟨_,a.1⟩ ⟨_,a.2⟩ ⟨_,b.1⟩ ⟨_,b.2⟩) e
  rw [map_panel,map_panel] at v
  exact .trans (.permute (((row_perm x .straight U false p q).append_right L).symm))
    (.trans v (.permute ((row_perm x V .straight true p q).append_right L)))

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
