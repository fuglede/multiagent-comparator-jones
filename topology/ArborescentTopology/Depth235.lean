import ArborescentTopology.RationalDepth

/-!
# Every rational triple of determinant one with orders two, three and five costs at least ten crossings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Assembly Extremal

namespace Budget

variable {a b c : ℕ} {u v w : V} {x y z : Expr}

theorem depth_mod (a b : ℕ) (h : 2 ≤ a) : depth a b = depth a (b%a) + b/a := by
  by_cases k : b < a
  · rw [Nat.mod_eq_of_lt k,Nat.div_eq_of_lt k,Nat.add_zero]
  have v := le_of_not_gt k
  rw [depth_left (by omega) v,depth_mod a (b-a) h,← Nat.mod_eq_sub_mod v,Nat.div_eq_sub_div (by omega) v]
  omega
termination_by b
decreasing_by omega

theorem depth_last (h : 2 ≤ a) (l : b%a = 1 ∨ b%a = a-1) : a ≤ depth a b := by
  rw [depth_mod _ _ h]
  refine le_trans ?_ (Nat.le_add_right _ _)
  rcases l with i|i
  · rw [i,depth_swap,depth_unit]
  rw [i,depth_right (by omega) (by omega),show a-(a-1) = 1 by omega,depth_unit]
  omega

theorem ordered (h : V.UnitVal (u.pair (v.sum w)))
    (f : u.q = 2) (g : v.q = 3) (k : w.q = 5) : 10 ≤ length u + length v + length w := by
  simp only [length,f,g,k]
  simp only [V.UnitVal,V.pair,V.sum,f,g,k] at h
  have i : 2 ≤ depth 2 u.p.natAbs := depth_last (by decide) (by omega)
  have j : 3 ≤ depth 3 v.p.natAbs := depth_last (by decide) (by omega)
  have p : 5 ≤ depth 5 w.p.natAbs := depth_last (by decide) (by omega)
  change 10 ≤ depth 2 u.p.natAbs + depth 3 v.p.natAbs + depth 5 w.p.natAbs
  omega

theorem permuted (h : V.UnitVal (u.pair (v.sum w)))
    (a : u.q = 2 ∨ v.q = 2 ∨ w.q = 2) (b : u.q = 3 ∨ v.q = 3 ∨ w.q = 3)
    (c : u.q = 5 ∨ v.q = 5 ∨ w.q = 5) : 10 ≤ length u + length v + length w := by
  have r : V.UnitVal (v.pair (w.sum u)) := by rwa [← V.rotate_pair]
  have t : V.UnitVal (w.pair (u.sum v)) := by rwa [← V.rotate_pair]
  have p {d e f : V} (x : V.UnitVal (d.pair (e.sum f))) : V.UnitVal (d.pair (f.sum e)) := by
    rwa [show f.sum e = e.sum f by apply V.eq <;> simp only [V.sum] <;> ring]
  have d : u.q = 2 ∧ v.q = 3 ∧ w.q = 5 ∨ v.q = 2 ∧ w.q = 3 ∧ u.q = 5 ∨
      w.q = 2 ∧ u.q = 3 ∧ v.q = 5 ∨ v.q = 2 ∧ u.q = 3 ∧ w.q = 5 ∨
      u.q = 2 ∧ w.q = 3 ∧ v.q = 5 ∨ w.q = 2 ∧ v.q = 3 ∧ u.q = 5 := by grind only
  rcases d with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩
  · exact ordered h i j k
  · have := ordered r i j k;omega
  · have := ordered t i j k;omega
  · have := ordered (p r) i j k;omega
  · have := ordered (p h) i j k;omega
  have := ordered (p t) i j k;omega

theorem orient_length (u : V) : length (Raw.orient u) = length u := by
  rw [Raw.orient]
  split
  · rfl
  simp [length,V.sign]

theorem triple {v : Tree.Vertex} {f : Frame v} (a : x.box) (b : y.box) (c : z.box)
    (e : f.a.x = Raw.orient z.vec) (g : f.b.x = Raw.orient x.vec)
    (k : f.c.x = Raw.orient y.vec) (p : Connector.Poincare v) :
    10 ≤ x.cost + y.cost + z.cost := by
  rw [Connector.Poincare,f.denoms.1,f.denoms.2.1,f.denoms.2.2] at p
  have h := permuted (u := f.a.x) (v := f.b.x) (w := f.c.x)
    (by rw [← f.wa];exact f.a.unit) p.1 p.2.1 p.2.2
  rw [e,g,k,orient_length,orient_length,orient_length] at h
  have := leaf_cost a
  have := leaf_cost b
  have := leaf_cost c
  omega

end Budget

end Jones.Arborescent.Pillow.Geometry.Direct
