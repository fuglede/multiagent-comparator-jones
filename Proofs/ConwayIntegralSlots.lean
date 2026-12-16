import Proofs.ConwayDescent

/-!
Sliding twists between slots of a cyclic numerator. This applies to
the bracket itself, and leaves no free shift-compatibility parameter.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

variable {n : Int} {F G : C → C} {x y z : C}

theorem Powers.slide (p : Powers n F G) (x y : C) :
    pair (F x) (G y) = pair x y := by
  induction p with
  | start => rfl
  | forward _ i => rw [pair_D,(cancel _).1]; exact i
  | reverse _ i => rw [pair_B,(cancel _).2]; exact i

theorem Powers.add (p : Powers n F G) (x y : C) :
    join (F x) y = F (join x y) := by
  induction p with
  | start => rfl
  | forward _ i => rw [add_D,i]
  | reverse _ i => rw [add_B,i]

theorem Powers.extract (p : Powers n F G) (h : Rational (F x)) : Rational x := by
  induction p with
  | start => exact h
  | forward _ i =>
    have y := h.back
    rw [(cancel _).2] at y
    exact i y
  | reverse _ i =>
    have y := h.down
    rw [(cancel _).1] at y
    exact i y

theorem Powers.triple (p : Powers n F G) (x y z : C) :
    pair (join (F x) y) (G z) = pair (join x y) z := by
  rw [p.add,p.slide]

theorem Rational.integer (r : Rational x) (u : x.a.c = 1 ∨ x.a.c = -1)
    (s : Rational y) : Rational (join x y) := by
  obtain ⟨⟨_,p⟩,_,v⟩ := r.lattice.coords
  change x.b.c = p at v
  obtain ⟨n,t⟩ : ∃ n : Int, x.b.c+n*x.a.c = 0 := by
    rcases u with h|h
    · exact ⟨-p,by grind⟩
    · exact ⟨p,by grind⟩
  obtain ⟨F,G,w⟩ := powers n
  obtain ⟨g,b⟩ := (w.rat r).axis ((w.coords x).2.trans t)
  have e : F x = scale (F x).a H := by rw [scale_H,← b]
  apply w.extract
  rw [← w.add,e,add_phase,addH]
  exact s.scaled g

theorem infinity_join (h : Rational x) (s : Rational y)
    (v : y.a.c = 1 ∨ y.a.c = -1) : Rational (join x y) := by
  rw [add_comm]; exact s.integer v h

theorem Det.swap (x y z : C) (h : Det (join x y) z) : Det (join y x) z := by
  rwa [add_comm]

theorem Det.turn (h : Det (join x y) z) : Det (join y z) x := by
  apply Det.symm; unfold Det at *; rwa [← slide]

theorem K_turn (x y z : C) : K (join x y) z = K (join y z) x := by
  unfold K; rw [slide,commute]

theorem raw_eq (x y z : C) : Box.raw x y z = K (join x y) z := by
  unfold Box.raw K; rw [slide,add_comm z H,addH]

theorem unit_factor {m n : Int} (h : m*n = 1 ∨ m*n = -1) :
    m = 1 ∨ m = -1 := by
  have k : m.natAbs * n.natAbs = 1 := by rw [← Int.natAbs_mul]; omega
  have := Nat.eq_one_of_mul_eq_one_right k
  omega

theorem Det.infinite (h : Det (join x y) z) (r : Rational x) (s : Rational y)
    (t : Rational z) (u : x.a.c = 0) : y.a.c = 1 ∨ y.a.c = -1 := by
  have k := r.infinity u
  obtain ⟨i,p⟩ := s.lattice.coords
  obtain ⟨j,q⟩ := t.lattice.coords
  have v := k.1.1
  have g : (i.q*j.q) = 1 ∨ (i.q*j.q) = -1 := by
    have e : ((i.q*j.q:Int):Rat) = 1 ∨ ((i.q*j.q:Int):Rat) = -1 := by
      simp only [At,Det,pair,join,add,shift,neg,mul] at p q h
      grind
    rcases e with e|e
    · exact Or.inl (Rat.intCast_inj.mp (by simpa using e))
    · exact Or.inr (Rat.intCast_inj.mp (by simpa using e))
  have z' := unit_factor g
  rw [p.1]
  rcases z' with v|v <;> rw [v] <;> decide +kernel

theorem small_cap (h : Det (join x y) z) (r : Rational x) (s : Rational y)
    (t : Rational z) (u : -1 ≤ x.a.c ∧ x.a.c ≤ 1) : K (join x y) z = 0 := by
  obtain ⟨a,i,_⟩ := r.lattice.coords
  have j : -1 ≤ a.q ∧ a.q ≤ 1 := by
    constructor <;> apply Rat.intCast_le_intCast.mp <;> grind
  have k : x.a.c = 0 ∨ x.a.c = 1 ∨ x.a.c = -1 := by
    rw [i]; rcases (show a.q = 0 ∨ a.q = 1 ∨ a.q = -1 by omega) with e|e|e <;>
      rw [e] <;> decide +kernel
  rcases k with k|k
  · exact rational_cap (infinity_join r s (h.infinite r s t k)) t h
  · exact rational_cap (r.integer k s) t h

end Jones.Arborescent.Raw
