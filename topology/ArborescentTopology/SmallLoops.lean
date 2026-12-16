import ArborescentTopology.LoopValue

/-!
# Local potentials from null-homotopic small loops
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X G : Type} [TopologicalSpace X] [AddCommGroup G] {x y z : X}

/-- Loops in each chosen neighborhood, based at its center, become null
in X. The neighborhoods need not be simply connected in themselves. -/
structure Small (X : Type) [TopologicalSpace X] where
  patch : X → Set X
  near : ∀ x, patch x ∈ 𝓝 x
  vanish : ∀ x (γ : _root_.Path x x), (∀ t, γ t ∈ patch x) →
    (_root_.Path.Homotopic.Quotient.mk γ) = .refl x

namespace Small

variable (s : Small X) (w : Weight X G)

open _root_.Path.Homotopic.Quotient

def increment (x y : X) : G := by
  classical
  exact if h : JoinedIn (s.patch x) x y then w.val (.mk h.choose) else 0

theorem read_path (p : _root_.Path x y) (a : ∀ t, p t ∈ s.patch x) :
    s.increment w x y = w.val (.mk p) := by
  have j : JoinedIn (s.patch x) x y := ⟨p,a⟩
  rw [increment,dite_eq_left j]
  have t := s.vanish x (j.choose.trans p.symm) (by
    intro u
    rw [_root_.Path.trans_apply]
    split
    · exact j.choose_spec _
    exact a _)
  rw [mk_trans,mk_symm] at t
  have e := w.trans (.mk j.choose) (_root_.Path.Homotopic.Quotient.mk p).symm
  rw [t,w.refl,w.symm,← sub_eq_add_neg,eq_comm,sub_eq_zero] at e
  exact e

theorem read_tail (h : JoinedIn (s.patch x) x y) (p : _root_.Path y z)
    (a : ∀ t, p t ∈ s.patch x) :
    w.val (.mk p) = s.increment w x z - s.increment w x y := by
  obtain ⟨q,b⟩ := h
  have t := s.read_path w (q.trans p) (by
    intro u
    rw [_root_.Path.trans_apply]
    split
    · exact b _
    exact a _)
  rw [t,s.read_path w q b,mk_trans,w.trans,add_sub_cancel_left]

theorem closed [LocallyPathConnectedSpace X] : Closed (s.increment w) := by
  intro x
  refine ⟨s.increment w x,?_⟩
  filter_upwards [pathComponentIn_mem_nhds (s.near x),eventually_eventually_nhds.mpr
    (show ∀ᶠ y in 𝓝 x, y ∈ s.patch x from s.near x)] with y h v
  filter_upwards [pathComponentIn_mem_nhds (inter_mem (s.near y) v)] with z k
  obtain ⟨p,a⟩ := k
  exact (s.read_path w p (fun t => (a t).1)).trans (s.read_tail w h p (fun t => (a t).2))

end Small

end Jones.Arborescent.Pillow.Geometry.Periods
