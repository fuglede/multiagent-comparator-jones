import ArborescentTopology.LucchesiYounger

/-!
# Dual edges and connectivity from the crossing data
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

namespace PlanarData

variable (B : PlanarData π R)

include B in
theorem regions : Nonempty R ∧ Finite R :=
  Nat.card_pos_iff.mp (by rw [B.euler];omega)

/-- The local orientation uses the right-hand region as the tail of
the dual edge. These choices may initially disagree at the two ends. -/
def arm (v : Visit n) (d : Bool) : R × R :=
  if v.2 then (B.face v.1 true d,B.face v.1 false d)
  else (B.face v.1 d false,B.face v.1 d true)

def reverse (b : Bool) (x : R × R) := if b then Prod.swap x else x

theorem pair (v d) : {(B.arm v d).1,(B.arm v d).2} = incident B.face v d := by
  rcases v with ⟨i,_|_⟩
  · rfl
  exact Set.pair_comm _ _

theorem endpoints (v) : B.arm (π v) false = B.arm v true ∨
    B.arm (π v) false = Prod.swap (B.arm v true) := by
  have t := (B.pair (π v) false).trans ((B.matching v).symm.trans (B.pair v true).symm)
  exact (Set.pair_eq_pair_iff.mp t).imp (fun h => Prod.ext h.1 h.2) (fun h => Prod.ext h.1 h.2)

def twist (v : Visit n) : Bool := decide (B.arm (π v) false ≠ B.arm v true)

theorem align (v) : B.arm (π v) false = reverse (B.twist v) (B.arm v true) := by
  unfold twist reverse
  split
  · exact (B.endpoints v).resolve_left (of_decide_eq_true ‹_›)
  by_contra v
  exact ‹¬ decide _ = true› (decide_eq_true v)

theorem ends {T : Type} (f : R → T)
    (h : ∀ v, f (B.arm v true).1 = f (B.arm v true).2) (v d) :
    f (B.arm v d).1 = f (B.arm v d).2 := by
  cases d
  · obtain ⟨u,rfl⟩ := π.surjective v
    rcases B.endpoints u with t|t
    · rw [t];exact h u
    rw [t];exact (h u).symm
  exact h v

theorem constant {T : Type} (f : R → T)
    (h : ∀ v, f (B.arm v true).1 = f (B.arm v true).2) (x y : R) : f x = f y := by
  have k (i a b) : f (B.face i a b) = f (B.face i false false) := by
    have r : f (B.face i a false) = f (B.face i a true) := B.ends f h (i,false) a
    have c : f (B.face i true false) = f (B.face i false false) := B.ends f h (i,true) false
    cases a <;> cases b <;> grind
  let g (v : Visit n) := f (B.face v.1 false false)
  have w (v : Visit n) (d) : f (B.arm v d).1 = g v := by
    rcases v with ⟨i,_|_⟩ <;> exact k _ _ _
  have j (v : Visit n) : g (π v) = g v := by
    rw [← w (π v) false,← w v true]
    rcases B.endpoints v with t|t
    · rw [t]
    rw [t];exact (h v).symm
  obtain ⟨i,a,b,rfl⟩ := B.exhaust x
  obtain ⟨l,c,d,rfl⟩ := B.exhaust y
  have u := B.circuit {v | g v = g (i,false)} ⟨(i,false),rfl⟩ (fun v m => (j v).trans m)
  have r : g (l,false) = g (i,false) := show (l,false) ∈ {v | g v = g (i,false)} by rw [u];trivial
  exact (k i a b).trans (r.symm.trans (k l c d).symm)

end PlanarData

end Jones.Arborescent.Pillow.Geometry.Screen
