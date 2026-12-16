import ArborescentTopology.Interchange

/-!
# Attaching a knot to one horizontal strand and moving the attachment through a marking
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Diagram (toggle)

attribute [local irreducible] Ball.pt wedge slice embed

def OneStrand (J : Set Ball) :=
  Collared J ∧ ∃ v, ∀ x, reflectAxis v (xy x).2 ≤ 0 → (x ∈ J ↔ x ∈ flat)

variable {J A : Set Ball}

theorem shift_flat (k : V) : action M.one k flat = flat :=
  action_slope _ _ ⟨1,0⟩ (by decide)

theorem shift_lift (k : V) (x : Ball) (A : Set Ball) :
    lift M.one k x ∈ action M.one k A ↔ x ∈ A := by
  obtain ⟨f, h⟩ := lift_homeo (g := M.one) (by decide) k
  change _ ∈ lift M.one k '' _ ↔ _
  rw [← h]
  exact f.injective.mem_set_image

theorem shift_reduce (k : V) : ∃ u v, ∀ A, action M.one k A = action M.one (shiftBy u v) A := by
  obtain ⟨u,v,e⟩ := reduce_offset k
  exact ⟨u,v,fun A => congrArg (fun f => f '' A) e⟩

theorem OneStrand.shift (h : OneStrand J) (k : V) : OneStrand (action M.one k J) := by
  obtain ⟨j,b,r⟩ := h
  obtain ⟨u,v,e⟩ := shift_reduce k
  rw [e]
  refine ⟨j.marking _ _ (by decide), toggle v b, ?_⟩
  intro x t
  obtain ⟨F,z⟩ := lift_homeo (g := M.one) (by decide) (shiftBy u v)
  have f : Function.Surjective (lift M.one (shiftBy u v)) := z ▸ F.surjective
  obtain ⟨y,rfl⟩ := f x
  rw [(flip_view ..).1] at t
  change reflectAxis (toggle v b) (reflectAxis v (xy y).2) ≤ 0 at t
  have m : reflectAxis b (xy y).2 ≤ 0 := by
    cases v <;> cases b <;> simpa [toggle, reflectAxis] using t
  rw [shift_lift, r y m]
  exact (by simpa only [shift_flat] using (shift_lift (shiftBy u v) y flat).symm)

theorem OneStrand.upper (h : OneStrand J) (u : Bool) :
    ∃ v, Upper (action M.one (shiftBy u v) J) := by
  obtain ⟨j,v,r⟩ := h
  refine ⟨v,j.marking _ _ (by decide),?_⟩
  intro x t
  obtain ⟨F,z⟩ := lift_homeo (g := M.one) (by decide) (shiftBy u v)
  have f : Function.Surjective (lift M.one (shiftBy u v)) := z ▸ F.surjective
  obtain ⟨y,rfl⟩ := f x
  rw [(flip_view ..).1] at t
  rw [shift_lift, r y t]
  exact (by simpa only [shift_flat] using (shift_lift (shiftBy u v) y flat).symm)

theorem translate_attach (i : Bool) (k : V) (A J : Set Ball) :
    ∃ j, action M.one k (attach i A J) = attach j (action M.one k A) (action M.one k J) := by
  obtain ⟨u,v,e⟩ := shift_reduce k
  simp only [e]
  exact ⟨_,flip_attach ..⟩

theorem move_attachment (a : Collared A) (h : OneStrand J) (i : Bool)
    (g : M) (d : g.det = 1) (k : V) :
    ∃ j l, Relative (action g k (attach i A J))
      (attach j (action g k A) (action M.one l J)) := by
  obtain ⟨v,b⟩ := h.upper (!i)
  let r := shiftBy (!i) v
  obtain ⟨s,w⟩ := (protected_marking g d).2
  have f := w (a.marking M.one r (by decide)) b
  have u : action M.one r (attach i A J) =
      join (action M.one r A) (action M.one r J) := by
    rw [show r = _ from rfl, flip_attach, show toggle (!i) i = true by cases i <;> rfl]
    rfl
  change Relative (action g s (join (action M.one r A) (action M.one r J)))
      (attach true (action g s (action M.one r A)) (action M.one r J)) at f
  rw [← u, action_comp, action_comp, show g.mul M.one = g by simp [M.mul,M.one]] at f
  let z := M.plus (g.act r) s
  let t : V := ⟨k.q-z.q, k.p-z.p⟩
  have p := action_relative f M.one t (by decide)
  obtain ⟨j,e⟩ := translate_attach true t (action g z A) (action M.one r J)
  change Relative (action M.one t (action g z (attach i A J))) _ at p
  have m (X : Set Ball) : action M.one t (action g z X) = action g k X :=
    (Diagram.translate_action X g k z).symm
  rw [e, m, m, action_comp, show M.one.mul M.one = M.one by rfl] at p
  exact ⟨_,_,p⟩

end Jones.Arborescent.Pillow.Geometry.Insertion
