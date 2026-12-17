import ArborescentTopology.PuncturedStrands

/-!
# The open intervals between consecutive visits in a traversal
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

local notation "dist" => CircuitOrder.dist

variable {π : Equiv.Perm α} {z : α → Angle} {v w : α}

def interval (z : α → Angle) (π : Equiv.Perm α) (v : α) : Set Angle :=
  {u | dist (z v) u < dist (z v) (z (π v))}

theorem avoids (p : Next z π) {u} (h : u ∈ interval z π v) (w) : u ≠ z w := by
  rintro rfl
  exact (not_lt.mpr (p v w)) h

theorem separate (p : Next z π) (a : Function.Injective z) {u}
    (h : u ∈ interval z π v) (r : u ∈ interval z π w) : v = w := by
  rcases lt_trichotomy (dist (z v) u) (dist (z w) u) with j|j|j
  · have t : dist (z w) (z v) = dist (z w) u - dist (z v) u :=
      CircuitOrder.unique (by linarith) (by linarith [bounded (z w) u,CircuitOrder.positive (z v) u]) (by
        change phase (dist (z w) u) - phase (dist (z v) u) = _
        rw [value,value,sub_sub_sub_cancel_left])
    have := lt_of_lt_of_le (show dist (z w) u < _ from r) (p w v)
    linarith [CircuitOrder.positive (z v) u]
  · have t := congrArg phase j
    rw [value,value,sub_right_inj] at t
    exact a t
  have t : dist (z v) (z w) = dist (z v) u - dist (z w) u :=
    CircuitOrder.unique (by linarith) (by linarith [bounded (z v) u,CircuitOrder.positive (z w) u]) (by
      change phase (dist (z v) u) - phase (dist (z w) u) = _
      rw [value,value,sub_sub_sub_cancel_left])
  have := lt_of_lt_of_le (show dist (z v) u < _ from h) (p v w)
  linarith [CircuitOrder.positive (z w) u]

theorem interval_topology [Nontrivial α] (p : Next z π) (a : Function.Injective z) (v) :
    IsOpen (interval z π v) ∧ IsConnected (interval z π v) := by
  obtain ⟨l,r,h⟩ := p.arc a v
  have e : interval z π v = Winding.gap l r := Set.ext fun _ => (between h).symm
  rw [e]
  exact ⟨phase_quotient.isOpenMap _ isOpen_Ioo,
    (isConnected_Ioo h.2.2.1).image _ phase_quotient.continuous.continuousOn⟩

theorem half_inside : (0:I) < half ∧ half < 1 := by
  exact ⟨show (0:ℝ) < half.val by norm_num [half],show half.val < (1:ℝ) by norm_num [half]⟩

variable {l : I → ℝ}

theorem exit_interval (c : Continuous l) (d : StrictMono l) (m : phase (l half) = z v)
    (u : ∀ t, t ≠ half → ∀ i, phase (l t) ≠ z i) :
    phase (l 1) ∈ interval z π v := by
  have b : l 1 < l half + dist (z v) (z (π v)) := by
    by_contra! h
    obtain ⟨t,_,e⟩ := intermediate_value_Icc half_inside.2.le c.continuousOn
      (show _ ∈ Set.Icc (l half) (l 1) from
        ⟨le_add_of_nonneg_right (CircuitOrder.positive _ _).le,h⟩)
    have a : t ≠ half := by
      intro q
      rw [q] at e
      linarith [CircuitOrder.positive (z v) (z (π v))]
    exact u t a _ ((congrArg phase e).trans (reach m _))
  change dist (z v) (phase (l 1)) < dist (z v) (z (π v))
  have j := CircuitOrder.length (d half_inside.2)
    (by linarith [bounded (z v) (z (π v))])
  rw [m] at j
  linarith

theorem entry_interval (c : Continuous l) (d : StrictMono l) (m : phase (l half) = z v)
    (u : ∀ t, t ≠ half → ∀ i, phase (l t) ≠ z i) :
    phase (l 0) ∈ interval z π (π.symm v) := by
  let w := π.symm v
  let r := l half - dist (z w) (z v)
  have a : phase r = z w := by
    change phase (l half) - phase (dist (z w) (z v)) = _
    rw [m,value,sub_sub_cancel]
  have b : r < l 0 := by
    by_contra! h
    obtain ⟨t,_,e⟩ := intermediate_value_Icc half_inside.1.le c.continuousOn
      (show r ∈ Set.Icc (l 0) (l half) from
        ⟨h,sub_le_self _ (CircuitOrder.positive _ _).le⟩)
    have j : t ≠ half := by
      intro q
      rw [q] at e
      unfold r at e
      linarith [CircuitOrder.positive (z w) (z v)]
    exact u t j _ ((congrArg phase e).trans a)
  change dist (z w) (phase (l 0)) < dist (z w) (z (π (π.symm v)))
  rw [π.apply_symm_apply]
  have j := CircuitOrder.length b (by unfold r;linarith [bounded (z w) (z v),d half_inside.1])
  rw [a] at j
  rw [j]
  unfold r
  linarith [d half_inside.1]

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
