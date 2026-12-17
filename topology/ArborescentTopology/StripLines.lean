import ArborescentTopology.GridNeighbors

/-!
# Wiring consecutive cells on both coordinate axes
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

def thread (u : α → Bool → ι) (b : ι) : ι → List α → List (Gate ι)
  | a, [] => [.wire a b]
  | a, i :: R => [.wire a (u i false)] ++ thread u b (u i true) R

theorem thread_cut (u : α → Bool → ι) (a b : ι) (A B : List α) (i j : α) :
    thread u b a (A ++ i :: j :: B) = thread u (u i false) a A ++
      [.wire (u i true) (u j false)] ++ thread u b (u j true) B := by
  induction A generalizing a with
  | nil => rfl
  | cons k A ih => simp only [List.cons_append,thread,ih,List.append_assoc]

theorem thread_congr {u v : α → Bool → ι} (a b : ι) (g : ∀ i ∈ R, u i = v i) :
    thread u b a R = thread v b a R := by
  induction R generalizing a with
  | nil => rfl
  | cons k R ih =>
    rw [thread,thread,g k (.head _),ih _ (fun _ m => g _ (.tail _ m))]

theorem thread_uses {u : α → Bool → ι} {a b : ι} (ha : f a) (hb : f b)
    (g : ∀ i ∈ R, ∀ t, f (u i t)) : Uses f (thread u b a R) := by
  induction R generalizing a with
  | nil => exact Uses.wire ha hb
  | cons i R ih =>
    exact (Uses.wire ha (g _ (.head _) _)).append (ih (g _ (.head _) _) (fun _ m => g _ (.tail _ m)))

theorem thread_map (u : α → Bool → ι) (a b : ι) (R : List α) (g : ι → κ) :
    (thread u b a R).map (Gate.map g) = thread (fun i t => g (u i t)) (g b) (g a) R := by
  induction R generalizing a with
  | nil => rfl
  | cons i R ih =>
    rw [thread,thread,List.map_append,ih]
    rfl

theorem uses_flatMap {M : α → List (Gate ι)} (t : ∀ i ∈ R, Uses f (M i)) : Uses f (R.flatMap M) := by
  induction R with
  | nil => exact Uses.nil _
  | cons i R ih => exact (t _ (.head _)).append (ih fun _ g => t _ (.tail _ g))

theorem flat_pair (u v : α → List ι) (R : List α) :
    (R.flatMap fun i => u i ++ v i).Perm (R.flatMap u ++ R.flatMap v) := by
  induction R with
  | nil => exact .refl _
  | cons i R ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons]
    refine (ih.append_left _).trans ?_
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    ac_rfl

def western (F : α → Lane ι) (i : α) (t : Bool) := if t then (F i).top.1 else (F i).bot.1

def eastern (F : α → Lane ι) (i : α) (t : Bool) := if t then (F i).top.2 else (F i).bot.2

def stack (F : α → Lane ι) (after : Bool) (p q : ι × ι) (R : List α) :=
  seam .straight p (nextEdge F q R) ++ rows F after .straight q R

theorem stack_perm (F : α → Lane ι) (after : Bool) (p q : ι × ι) (R : List α) :
    (stack F after p q R).Perm (R.flatMap (fun i => (F i).draw after) ++
      thread (western F) q.1 p.1 R ++ thread (eastern F) q.2 p.2 R) := by
  induction R generalizing p with
  | nil => exact .refl _
  | cons i R ih =>
    have t : stack F after p q (i :: R) = seam .straight p (F i).bot ++
        (F i).draw after ++ stack F after (F i).top q R := by
      simp only [stack,nextEdge,rows,ite_self,List.append_assoc]
    rw [t,List.flatMap_cons,thread,thread]
    refine ((ih (F i).top).append_left _).trans ?_
    rw [show seam .straight p (F i).bot = [Gate.wire p.1 (western F i false)] ++
      [Gate.wire p.2 (eastern F i false)] from rfl,← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add,western,eastern,ite_true,Bool.false_eq_true,ite_false]
    ac_rfl

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
