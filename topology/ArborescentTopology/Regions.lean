import ArborescentTopology.TiedInterval

/-!
# A bound on actual connected components of the complement
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {ι : Type}

variable {α : Type}

abbrev Faces (A : Set Boundary) := ConnectedComponents ↥(Aᶜ)

theorem same_face {x y : ↥(Aᶜ)} (h : y.val ∈ connectedComponentIn Aᶜ x.val) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  rw [connectedComponentIn_eq_image x.prop] at h
  obtain ⟨z,k,e⟩ := h
  obtain rfl := Subtype.ext e
  exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq k)

theorem border (a : IsClosed A) (p : Boundary) :
    frontier (connectedComponentIn Aᶜ p) ⊆ A := by
  rw [a.isOpen_compl.connectedComponentIn.frontier_eq]
  rintro x ⟨b,d⟩
  by_contra v
  have t := mem_connectedComponentIn (show x ∈ Aᶜ from v)
  obtain ⟨y,h,e⟩ := mem_closure_iff.mp b _ a.isOpen_compl.connectedComponentIn t
  exact d (((connectedComponentIn_eq h).trans (connectedComponentIn_eq e).symm).subset t)

theorem regions (a : IsClosed A) {m : ℕ} (f : Fin (m+1) ↪ Faces A) :
    Nonempty (Regions A (Fin m)) := by
  choose x e using fun i => ConnectedComponents.surjective_coe (f i)
  have t {i j} (h : (x j).val ∈ connectedComponentIn Aᶜ (x i).val) : i = j :=
    f.injective ((e _).symm.trans ((same_face h).trans (e _)))
  exact ⟨(x 0).val,(x 0).prop,fun i => (x i.succ).val,
    fun i => connectedComponentIn Aᶜ (x i.succ).val,
    fun i => mem_connectedComponentIn (x i.succ).prop,fun i => (x i.succ).prop,
    fun _ => a.isOpen_compl.connectedComponentIn,fun _ => border a _,
    fun i h => i.succ_ne_zero (t h),fun _ _ h => Fin.succ_injective _ (t h)⟩

theorem finite_card {β : Type} {n : ℕ} (h : ∀ m, (Fin m ↪ β) → m ≤ n) :
    Finite β ∧ Nat.card β ≤ n := by
  have t : Finite β := by
    by_contra v
    have := (show Infinite β from ⟨v⟩)
    exact (Nat.not_succ_le_self n) (h (n+1) (Fin.valEmbedding.trans (Infinite.natEmbedding β)))
  exact ⟨t,h _ (Finite.equivFin β).symm.toEmbedding⟩

theorem Ties.faces [Fintype α] (T : Ties A α) :
    Finite (Faces A) ∧ Nat.card (Faces A) ≤ Fintype.card α + 1 := by
  have a : IsClosed A := T.covers ▸ (isCompact_range T.cont).isClosed
  apply finite_card
  rintro (_|m) f
  · exact Nat.zero_le _
  obtain ⟨R⟩ := regions a f
  have v := T.bound R
  rw [Fintype.card_fin] at v
  exact Nat.succ_le_succ v

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
