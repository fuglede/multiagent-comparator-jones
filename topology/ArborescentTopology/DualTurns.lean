import ArborescentTopology.PackedCover

/-!
# Nested cuts turn at each crossing according to the oriented smoothing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical

namespace Digraph

variable {R E ι : Type} {D : Digraph R E} {C : ι → Set R} {U V : Set R}
variable {e : E} {i j : ι}

variable {f g k : E}

def Turn (D : Digraph R E) (e f g k : E) :=
  (D.tail e = D.tail f ∧ D.head e = D.tail g ∧ D.head f = D.tail k ∧ D.head g = D.head k) ∨
  (D.head e = D.head f ∧ D.tail e = D.head g ∧ D.tail f = D.head k ∧ D.tail g = D.tail k)

theorem Turn.common (t : D.Turn e f g k) (p : D.Down U) (q : D.Down V)
    (a : D.Hit U e) (b : D.Hit V f) :
    (U ∩ V).Nonempty ∧ U ∪ V ≠ Set.univ := by
  rcases t with ⟨l,u,v,w⟩|⟨l,u,v,w⟩
  · refine ⟨⟨_,a.1,l.symm ▸ b.1⟩,fun d => ?_⟩
    rcases (show D.head g ∈ U ∪ V by rw [d];trivial) with m|m
    · exact a.2 (u.symm ▸ p g m)
    exact b.2 (v.symm ▸ q k (w ▸ m))
  refine ⟨⟨_,p g (u ▸ a.1),w.symm ▸ q k (v ▸ b.1)⟩,fun d => ?_⟩
  rcases (show D.head e ∈ U ∪ V by rw [d];trivial) with m|m
  · exact a.2 m
  exact b.2 (l ▸ m)

theorem Turn.same (t : D.Turn e f g k) (p : D.Packing ∅ C) (q : Nested C)
    (a : D.Hit (C i) e) (b : D.Hit (C j) f) : i = j := by
  obtain ⟨x,y⟩ := t.common (p.1 i).1.1 (p.1 j).1.1 a b
  have v : C i ⊆ C j ∨ C j ⊆ C i :=
    or_iff_not_imp_left.mpr fun l => by_contra fun r => q i j ⟨x,y,l,r⟩
  rcases t with ⟨m,_⟩|⟨m,_⟩ <;> rcases v with l|l
  · exact p.2 f i j ⟨m ▸ a.1,fun u => b.2 (l u)⟩ b
  · exact p.2 e i j a ⟨m.symm ▸ b.1,fun u => a.2 (l u)⟩
  · exact p.2 e i j a ⟨l a.1,fun u => b.2 (m ▸ u)⟩
  exact p.2 f i j ⟨l b.1,fun u => a.2 (m.symm ▸ u)⟩ b

end Digraph
variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

namespace PlanarData

variable {B : PlanarData π R} {c : Fin n → Bool}

theorem Coherent.turn (h : B.Coherent c) (i : Fin n) (b : Bool) :
    (B.graph c).Turn (π.symm (i,b)) (i,!b) (π.symm (i,!b)) (i,b) := by
  have l (v) : (B.graph c).tail (π.symm v) = (reverse (c v.1) (B.arm v false)).1 :=
    congrArg Prod.fst (h.at_end v)
  have r (v) : (B.graph c).head (π.symm v) = (reverse (c v.1) (B.arm v false)).2 :=
    congrArg Prod.snd (h.at_end v)
  simp only [Digraph.Turn,l,r]
  cases b <;> cases w : c i <;> simp [graph,reverse,arm,w]

end PlanarData

end Jones.Arborescent.Pillow.Geometry.Screen
