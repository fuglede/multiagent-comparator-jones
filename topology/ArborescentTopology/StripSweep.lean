import ArborescentTopology.StripScan

/-!
# Sliding an auxiliary crossing through an arbitrary finite strip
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

variable {α : Type} {F : α → Lane ι} {V U : Bridge} {p q : ι × ι} {L : List (Gate ι)}
    {i j : α} {R : List α} {f : ι → Prop}

/-- Each row owns six distinct internal names. Neither the exterior
nor any other row can use them. -/
structure Separate (F : α → Lane ι) (p q : ι × ι) (R : List α) (L : List (Gate ι)) : Prop where
  unique : R.Nodup
  inside : ∀ i ∈ R, Function.Injective (F i).m
  left : ∀ i ∈ R, Outside (F i).m (F i).l
  right : ∀ i ∈ R, Outside (F i).m (F i).r
  start : ∀ i ∈ R, Both (Outside (F i).m) p
  stop : ∀ i ∈ R, Both (Outside (F i).m) q
  other : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (F j).External (Outside (F i).m)
  outside : ∀ i ∈ R, Uses (Outside (F i).m) L

theorem Separate.tail (h : Separate F p q (i :: R) L) :
    Separate F (F i).top q R (seam .straight p (F i).bot ++ (F i).draw false ++ L) := by
  obtain ⟨x,n⟩ := List.nodup_cons.mp h.unique
  have t (j) (m : j ∈ R) := h.other j (.tail _ m) i (.head _) (by rintro rfl;exact x m)
  exact ⟨n,fun _ m => h.inside _ (.tail _ m),fun _ m => h.left _ (.tail _ m),
    fun _ m => h.right _ (.tail _ m),fun _ m => (t _ m).upper,fun _ m => h.stop _ (.tail _ m),
    fun _ a _ b => h.other _ (.tail _ a) _ (.tail _ b),fun _ m =>
      (((h.start _ (.tail _ m)).seam (t _ m).bottom _).append ((t _ m).gates _)).append
        (h.outside _ (.tail _ m))⟩

theorem Separate.rest (h : Separate F p q (i :: R) L) :
    Both (Outside (F i).m) (nextEdge F q R) ∧
      Uses (Outside (F i).m) (rows F true .straight q R ++ L) := by
  have x := (List.nodup_cons.mp h.unique).1
  obtain ⟨u,v⟩ := rows_external (h.stop i (.head _)) (F:=F) (R:=R)
    (fun j m => h.other i (.head _) j (.tail _ m) (by rintro rfl;exact x m)) true .straight
  exact ⟨u,v.append (h.outside _ (.head _))⟩

theorem Chain.move [Fintype ι] (g : Chain F V R U) (h : Separate F p q R L) :
    Move (network ι (initial F U p q R ++ L)) (network ι (finalRows F V p q R ++ L)) := by
  induction g generalizing p L with
  | nil => exact .refl _
  | @cons V T U i R a _ ih =>
    rw [initial_cons,final_cons]
    have w := ih h.tail
    refine Move.trans (.permute (List.perm_append_comm.append_right _)) ?_
    rw [List.append_assoc]
    refine Move.trans w ?_
    rw [← List.append_assoc]
    refine Move.trans (.permute (List.perm_append_comm.append_right _)) ?_
    have t := a.move (h.inside i (.head _)) (h.left i (.head _)) (h.right i (.head _))
      (h.start i (.head _)) h.rest.1 h.rest.2
    simpa only [finalRows,List.append_assoc] using t

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
