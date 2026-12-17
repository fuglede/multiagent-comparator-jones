import ArborescentTopology.GridSocketNames

/-!
# Translating the wire equations into continuity along the oriented legs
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

open Screen.Bracket.Model.Strip

variable {ι : Type} {k l : Index N} {o : Cell N → Bool} {z : Bool}

variable {A B R : List (Index N)}

variable {s : Bool} {v : 1 < N} {f t : Index N → Prop}

def BlankAt (P : Index N → Space) (S : Set Bool) (k : Index N) (s : Bool) (l : Index N) :=
  ¬ (k.1 ∈ S ∧ (k = l ∨ succ k = l)) ∧ lineCell k s l ∉ hits P S

def SameSide (P : Index N → Space) (g : Socket N → ι) (k s l) :=
  g (legPort P k s l false) = g (legPort P k s l true)

def Joins (P : Index N → Space) (S : Set Bool) (g : Socket N → ι) :=
  ∀ k : Index N, k.1 ∈ S →
    g (legPort P k false k true) = g (legPort P (pred k) true k false) ∧
    g (legPort P k false (succ k) false) = g (legPort P k true k true)

def Runs (P : Index N → Space) (S : Set Bool) (g : Socket N → ι) :=
  ∀ k s l, BlankAt P S k s l → SameSide P g k s l

variable {g : Socket N → ι}

theorem first_join (a : k.1 ∈ S) :
    Tied (drawAt P S o (.refl _) k k) g ↔
      g (legPort P k false k true) = g (legPort P (pred k) true k false) := by
  simp [drawAt,at_turn (show here k k from .inl rfl),rightTurn,topTurn,Strip.turn,
    chosen,a,Tile.draw,Tied.one,port_hor,port_ver]
  cases revH P k <;> cases revV P k <;> rfl

theorem second_join (v : 1 < N) (a : k.1 ∈ S) :
    Tied (drawAt P S o (.refl _) k (succ k)) g ↔
      g (legPort P k false (succ k) false) = g (legPort P k true k true) := by
  have t := port_ver P k (succ k) true
  rw [pred_succ] at t
  simp [drawAt,at_turn (show here k (succ k) from .inr rfl),rightTurn,topTurn,Strip.turn,
    chosen,a,Tile.draw,Tied.one,port_hor,t,(succ_ne v k).symm]
  cases revH P k <;> cases revV P (succ k) <;> rfl

theorem blank_vertical : BlankAt P S (pred l) true k ↔ BlankAt P S k false l := by
  have t : k = pred l ↔ succ k = l :=
    ⟨fun e => by rw [e,succ_pred],fun e => by rw [← e,pred_succ]⟩
  have f : (pred l).1 ∈ S ∧ (pred l = k ∨ l = k) ↔ k.1 ∈ S ∧ (k = l ∨ succ k = l) := by
    constructor
    · rintro ⟨a,rfl|rfl⟩
      · exact ⟨a,.inr (succ_pred _)⟩
      exact ⟨a,.inl rfl⟩
    rintro ⟨a,rfl|e⟩
    · exact ⟨a,.inr rfl⟩
    exact ⟨by rw [← t.mpr e];exact a,.inl (t.mpr e).symm⟩
  simp only [BlankAt,lineCell,ite_true,Bool.false_eq_true,ite_false,succ_pred,f]

theorem blank_draw (a : BlankAt P S k false l) (o) : atTile P S o k l = .blank := by
  by_cases e : here k l
  · have t : k.1 ∉ S := fun h => a.1 ⟨h,e⟩
    simp [at_turn e,Strip.turn,chosen,t]
  exact no_tile e a.2 o

theorem blank_tied (a : BlankAt P S k false l) :
    Tied (drawAt P S o (.refl _) k l) g ↔
      SameSide P g k false l ∧ SameSide P g (pred l) true k := by
  simp only [drawAt,blank_draw a,Tile.draw,Tied.wire_cons,Tied.nil,and_true,SameSide,port_hor,port_ver,
    Equiv.refl_apply]
  cases revH P k <;> cases revV P l <;> simp [eq_comm]

theorem tied_tiles (v : 1 < N) :
    (∀ k l, Tied (drawAt P S o (.refl _) k l) g) ↔ Joins P S g ∧ Runs P S g := by
  constructor
  · intro h
    refine ⟨fun k a => ⟨(first_join a).mp (h _ _),(second_join v a).mp (h _ _)⟩,?_⟩
    rintro k (_|_) l a
    · exact ((blank_tied a).mp (h _ _)).1
    have t := blank_vertical (P:=P) (S:=S) (l:=succ k) (k:=l)
    have w := (blank_tied (t.mp (by rwa [pred_succ]))).mp (h _ _)
    simpa only [pred_succ] using w.2
  rintro ⟨j,r⟩ k l
  by_cases a : (k,l) ∈ hits P S
  · rw [drawAt,Hit.at_cross a,Tile.draw]
    cases o (k,l) <;> apply Tied.cross_cons.mpr <;> exact Tied.nil _
  by_cases e : k.1 ∈ S ∧ here k l
  · rcases e with ⟨w,rfl|rfl⟩
    · exact (first_join w).mpr (j _ w).1
    exact (second_join v w).mpr (j _ w).2
  have t : BlankAt P S k false l := ⟨e,a⟩
  exact (blank_tied t).mpr ⟨r _ _ _ t,r _ _ _ (blank_vertical.mpr t)⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
