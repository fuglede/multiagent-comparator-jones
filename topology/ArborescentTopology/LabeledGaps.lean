import ArborescentTopology.CrossingNames

/-!
# Continuous labels on the knot minus its crossing visits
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

def pathEdge (D : Crossings K n) (e : Angle ≃ₜ K)
    (π : Equiv.Perm (Visit n)) (v : Visit n) :=
  (Subtype.val ∘ e) '' interval (D.index e) π v

variable {v w : Visit n} {x : RoundThree}

theorem apart (p : Next (D.index e) π) (a : x ∈ pathEdge D e π v)
    (b : x ∈ pathEdge D e π w) : v = w := by
  obtain ⟨u,h,rfl⟩ := a
  obtain ⟨t,l,j⟩ := b
  have k : t = u := e.injective (Subtype.ext j)
  exact separate p (D.index_injective e) h (k ▸ l)

theorem whole (k : 0 < n) (p : Next (D.index e) π) (v) : IsConnected (pathEdge D e π v) := by
  have := visit_nontrivial k
  exact (interval_topology p (D.index_injective e) v).2.image _
    (continuous_subtype_val.comp e.continuous).continuousOn

namespace Reading

variable (R : Reading U D e)

include R in
theorem inside (p : Next (D.index e) π) (v) : pathEdge D e π v ⊆ U.cut := by
  rintro _ ⟨t,h,rfl⟩
  apply (R.cut_iff (e t)).mpr
  rw [e.symm_apply_apply]
  exact avoids p h

include R in
theorem cover (k : 0 < n) (π : Equiv.Perm (Visit n)) (a : x ∈ U.cut) :
    ∃ v, x ∈ pathEdge D e π v := by
  have := visit_nontrivial k
  let y : K := ⟨x,a.1⟩
  obtain ⟨v,h⟩ := CircuitOrder.inside π ((R.cut_iff y).mp a)
  exact ⟨v,e.symm y,h,congrArg Subtype.val (e.apply_symm_apply y)⟩

end Reading

def Shows (D : Crossings K n) (e : Angle ≃ₜ K) (π : Equiv.Perm (Visit n))
    (l : RoundThree → Bool) (x : Visit n → Bool) :=
  ∀ v, ∀ u ∈ pathEdge D e π v, l u = x v

variable {l m : RoundThree → Bool} {a b : Visit n → Bool}

theorem Shows.unique (h : Shows D e π l a) (j : Shows D e π l b)
    (k : 0 < n) (p : Next (D.index e) π) : a = b := by
  funext v
  obtain ⟨x,u⟩ := (whole k p v).nonempty
  exact (h v x u).symm.trans (j v x u)

theorem Shows.same (h : Shows D e π l a) (j : Shows D e π m a)
    (R : Reading U D e) (k : 0 < n) : EqOn l m U.cut := by
  intro x u
  obtain ⟨v,w⟩ := R.cover k π u
  exact (h v x w).trans (j v x w).symm

theorem Shows.cont (h : Shows D e π l a) (R : Reading U D e) (k : 0 < n)
    (p : Next (D.index e) π) : ContinuousOn l U.cut := by
  have := visit_nontrivial k
  let q := Subtype.val ∘ e
  have t : IsEmbedding q := IsEmbedding.subtypeVal.comp e.isEmbedding
  have j : q '' (q ⁻¹' U.cut) = U.cut := by
    refine image_preimage_eq_of_subset ?_
    intro x u
    exact ⟨e.symm ⟨x,u.1⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  rw [← j,t.isInducing.continuousOn_image_iff]
  intro y u
  obtain ⟨v,z,w,b⟩ := R.cover k π (show q y ∈ _ from u)
  have f : y ∈ interval (D.index e) π v := (t.injective b : z=y) ▸ w
  refine ContinuousAt.continuousWithinAt (continuousAt_const (y := a v) |>.congr_of_eventuallyEq ?_)
  filter_upwards [(interval_topology p (D.index_injective e) v).1.mem_nhds f] with s m
  exact h v _ ⟨s,m,rfl⟩

theorem show_labels (a : Visit n → Bool) (p : Next (D.index e) π) : ∃ l, Shows D e π l a := by
  let F (x : RoundThree) :=
    if h : ∃ v, x ∈ pathEdge D e π v then a h.choose else false
  refine ⟨F,fun v x h => ?_⟩
  have t : ∃ w, x ∈ pathEdge D e π w := ⟨v,h⟩
  rw [show F x = a t.choose from dite_eq_left t]
  exact congrArg a (apart p t.choose_spec h)

theorem read_labels (R : Reading U D e) (k : 0 < n) (p : Next (D.index e) π)
    (c : ContinuousOn l U.cut) : ∃ a, Shows D e π l a := by
  choose x u using fun v => (whole k p v).nonempty
  exact ⟨l ∘ x,fun v _ h => (whole k p v).isPreconnected.constant (c.mono (R.inside p v)) h (u v)⟩

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
