import ArborescentTopology.NetworkAssembly

/-!
# The three local moves with named boundary edges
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

namespace Part

variable {P Q R T : Part ι}

theorem Gate_oriented_map (g : ι → κ) (s i j : Bool) (a b u v : ι) :
    (Gate.oriented s i j a b u v).map g = Gate.oriented s i j (g a) (g b) (g u) (g v) := by
  cases i <;> cases j <;> rfl

theorem Same.one (s k : Bool) (a b : ι) :
    Same (patch (curlGates s k a b)) (plain [.wire a b]) := by
  constructor
  intro κ _ f A
  refine Move.trans ?_ (.symm (enclose_plain f A _))
  have h := Move.one A s k (f a) (f b)
  cases k <;> exact h

theorem Same.two (s i j : Bool) (a b u v : ι) :
    Same (patch (bigonGates s i j a b u v)) (plain [.wire a u,.wire b v]) := by
  constructor
  intro κ _ f A
  refine Move.trans ?_ (.symm (enclose_plain f A _))
  have g := Move.two A s i j (f a) (f b) (f u) (f v)
  cases i <;> cases j <;> exact g

theorem Same.three (s i j k : Bool) (a b u v e w : ι) :
    Same (patch (triangleL s i j k a b u v e w)) (patch (triangleR s i j k a b u v e w)) := by
  constructor
  intro κ _ f A
  have g := Move.three A s i j k (f a) (f b) (f u) (f v) (f e) (f w)
  cases i <;> cases j <;> cases k <;> exact g

theorem Same.perm {L M : List (Gate ι)} (w : L.Perm M) : Same (plain L) (plain M) := by
  constructor
  intro κ _ f A
  exact Move.trans (enclose_plain f A _) (Move.trans
    (Move.permute ((w.map _).append_right _)) (Move.symm (enclose_plain f A _)))

theorem Same.join_plain (A B : List (Gate ι)) : Same ((plain A).join (plain B)) (plain (A++B)) := by
  constructor
  intro κ _ f L
  refine Move.trans (enclose_join f L _ _) ?_
  refine Move.trans (enclose_plain (κ:=κ ⊕ Empty) _ _ B) ?_
  refine Move.trans ?_ (.symm (enclose_plain f L _))
  unfold plain
  refine Move.rename (Equiv.sumEmpty κ Empty) ?_
  simp only [List.map_append,map_comp]
  have t : Gate.map (id : κ → κ) = id := funext Gate.map_id
  rw [← List.append_assoc]
  change ((B.map (Gate.map f) ++ A.map (Gate.map f)) ++ L.map (Gate.map id)).Perm _
  rw [t,List.map_id]
  exact List.perm_append_comm.append_right _

theorem map_plain (f : ι → κ) (A : List (Gate ι)) :
    (plain A).map f = plain (A.map (Gate.map f)) := by
  simp only [plain,map,map_comp]
  rfl

theorem plain_hide (L : PatchList ι n) : Same (hide (plain L)) (patch L) := by
  unfold hide plain patch
  refine Same.rename (Equiv.sumEmpty _ Empty) ?_
  simp only [map_comp]
  have e : Sum.map (id : ι → ι) (Equiv.sumEmpty (Fin n) Empty) ∘
      (Equiv.sumAssoc ι (Fin n) Empty) ∘ inl = id := by funext y;cases y <;> rfl
  have j : Gate.map (id : ι ⊕ Fin n → _) = id := funext Gate.map_id
  rw [e,j,List.map_id]

end Part

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
