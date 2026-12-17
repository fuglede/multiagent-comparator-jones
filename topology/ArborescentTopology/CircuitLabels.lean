import ArborescentTopology.TraversalTips

/-!
# One binary choice per smoothing circuit in the actual traversal
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

open LocalCrossing

variable {K : Set RoundThree} {n : ℕ} {D : Crossings K n} {e : Angle ≃ₜ K}
variable {U : Strands α K} {π : Equiv.Perm (Visit n)}

def Follows (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) (x : Visit n → Bool) :=
  ∀ i b d, x (endEdge π (i,b) d) = x (endEdge π (i,!b) (d ^^ s i))

variable {s : Fin n → Bool} {x : Visit n → Bool} {l : RoundThree → Bool}

theorem follows (a : Read π s) : Follows π s (edge a) := by
  intro i b d
  cases h : s i
  · rw [Bool.xor_false]
    cases d <;> cases b
    · exact edge_turn a (.before i h)
    · exact (edge_turn a (.before i h)).symm
    · exact edge_turn a (.after i h)
    exact (edge_turn a (.after i h)).symm
  cases d
  · exact edge_turn a (.along i b h)
  have t := (edge_turn a (.along i (!b) h)).symm
  rw [Bool.not_not] at t
  exact t

theorem Follows.read (a : Follows π s x) : ∃ z : Read π s, edge z = x := by
  have t (v w) (u : Turn π s v w) : x v = x w := by
    cases u with
    | along i b h => have k := a i b false;rw [h] at k;exact k
    | before i h => have k := a i false false;rw [h] at k;exact k
    | after i h => have k := a i false true;rw [h] at k;exact k
  exact ⟨Quot.lift x t,rfl⟩

namespace Reading

variable (R : Reading U D e)

theorem congruent (h : Shows D e π l x) (t : α → Bool) (i b d) :
    l (U.run i b (bit d)) = l (U.run i (!b) (bit (if t i then d else !d))) ↔
      x (endEdge π (R.number i,b ^^ R.swap i) (R.outgoing i b d)) =
        x (endEdge π (R.number i,!(b ^^ R.swap i))
          (R.outgoing i b d ^^ R.convert t (R.number i))) := by
  rw [h _ _ (R.at_tip π i b d),h _ _ (R.at_tip π i (!b) _),R.next_out,R.across]
  rfl

theorem pairing (h : Shows D e π l x) (t : α → Bool) :
    U.mates t l ↔ Follows π (R.convert t) x := by
  constructor
  · intro j i b d
    obtain ⟨k,rfl⟩ := R.number.surjective i
    let a := b ^^ R.swap k
    have q : (a ^^ R.swap k) = b := by simp [a]
    have w : ∃ r, R.outgoing k a r = d := by
      unfold outgoing
      cases R.way k a <;> cases d <;> decide
    obtain ⟨r,z⟩ := w
    have o := (R.congruent h t k a r).mp (j k a r)
    rwa [q,z] at o
  exact fun a i b d => (R.congruent h t i b d).mpr (a ..)

theorem correspondence (k : 0 < n) (p : Next (D.index e) π) (t : α → Bool) :
    Nonempty ((U.rule t).Paint ≃ Read π (R.convert t)) := by
  have l (y : (U.rule t).Paint) : ∃ a : Read π (R.convert t), Shows D e π y.val (edge a) := by
    obtain ⟨u,h⟩ := read_labels R k p y.prop.1.1
    obtain ⟨a,rfl⟩ := ((R.pairing h t).mp y.prop.1.2).read
    exact ⟨a,h⟩
  choose F a using l
  suffices Function.Bijective F from ⟨Equiv.ofBijective _ this⟩
  constructor
  · intro y z h
    have b := a y
    rw [h] at b
    exact Rule.unique (b.same (a z) R k)
  intro x
  obtain ⟨u,b⟩ := show_labels (edge x) p
  obtain ⟨y,h⟩ := Rule.paint (P := U.rule t) (f := u)
    ⟨b.cont R k p,(R.pairing b t).mpr (follows x)⟩
  have d : Shows D e π y.val (edge x) :=
    fun v z l => (h (R.inside p v l)).trans (b v z l)
  exact ⟨y,edge_inj ((a y).unique d k p)⟩

theorem count (k : 0 < n) (p : Next (D.index e) π) (t : α → Bool) :
    Nat.card (U.rule t).Paint = 2^(loops π (R.convert t)) := by
  obtain ⟨j⟩ := R.correspondence k p t
  rw [Nat.card_congr j,Read,Nat.card_fun,show Nat.card Bool = 2 by
    rw [Nat.card_eq_fintype_card,Fintype.card_bool]]
  rfl

end Reading

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
