import ArborescentTopology.PatchWires

/-!
# The two-column strip and the exchange at a horizontal cut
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

/-- An empty cell propagates both names. At an elbow only the two
occupied sides are connected. -/
inductive Tile
  | blank
  | elbow (right top : Bool)
  | cross (s h i j : Bool)

def Tile.draw (l r b t : ι) : Tile → List (Gate ι)
  | blank => [.wire l r, .wire b t]
  | elbow e f => [.wire (endAt e l r) (endAt f b t)]
  | cross s h i j => [pass s h i j l b r t]

inductive Bridge
  | straight
  | exchange (s h i j : Bool)

def Bridge.draw (a b c d : ι) : Bridge → List (Gate ι)
  | straight => [.wire a c, .wire b d]
  | exchange s h i j => [pass s h i j a b c d]

theorem Tile.draw_map (f : ι → κ) (T : Tile) (l r b t) :
    (T.draw l r b t).map (Gate.map f) = T.draw (f l) (f r) (f b) (f t) := by
  cases T with
  | blank => rfl
  | elbow e h => cases e <;> cases h <;> rfl
  | cross => simp only [draw,List.map_cons,List.map_nil,map_pass]

theorem Bridge.draw_map (f : ι → κ) (T : Bridge) (a b c d) :
    (T.draw a b c d).map (Gate.map f) = T.draw (f a) (f b) (f c) (f d) := by
  cases T with
  | straight => rfl
  | exchange => simp only [draw,List.map_cons,List.map_nil,map_pass]

def cap (A B : Tile) (U : Bridge) (l r a b c d : ι) : PatchList ι 3 :=
  A.draw (inl l) (inr 0) (inl a) (inr 1) ++
  B.draw (inr 0) (inl r) (inl b) (inr 2) ++
  U.draw (inr 1) (inr 2) (inl c) (inl d)

def base (C D : Tile) (V : Bridge) (l r a b c d : ι) : PatchList ι 3 :=
  V.draw (inl a) (inl b) (inr 0) (inr 1) ++
  C.draw (inl l) (inr 2) (inr 1) (inl d) ++
  D.draw (inr 2) (inl r) (inr 0) (inl c)

/-- The columns switch places. The external names follow the original
columns, so the bottom-left column exits on the top right. -/
def Slide (ι : Type) (A B C D : Tile) (V U : Bridge) :=
  ∀ (l r a b c d : ι),
    Same (patch (cap A B U l r a b c d)) (patch (base C D V l r a b c d))

theorem slide_three (ι : Type) (s i j k : Bool) {x y z : Bool} (q : Coherent x y z) :
    Slide ι (.cross s x i j) (.cross s y i k) (.cross s y i k) (.cross s x i j)
      (.exchange s z j k) (.exchange s z j k) :=
  fun l r a b c d => through_all ι q s i j k l a b r c d

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
