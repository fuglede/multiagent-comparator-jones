import ArborescentTopology.UnrolledSheet

/-!
# All components of a lifted cylinder and their cyclic permutation
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Patch

namespace Winding
variable {X : Type} [TopologicalSpace X] {c : Cochain (X × Angle) ℤ} {n : ℤ}
variable (w : Winding c n)

def number (p : Sheet c) : ZMod n.natAbs := (w.onto p).choose

theorem number_lane (m : ℤ) (z : X × ℝ) : w.number (w.lane m z) = m := by
  obtain ⟨u,e⟩ := (w.onto (w.lane m z)).choose_spec
  exact w.same_lane _ _ u z e

theorem near (p : Sheet c) : ∀ᶠ q in 𝓝 p, w.number q = w.number p := by
  obtain ⟨m,z,rfl⟩ := w.onto p
  have t := (w.open_lane m).image_mem_nhds (univ_mem (α := X × ℝ) (f := 𝓝 z))
  filter_upwards [t] with q a
  obtain ⟨u,_,rfl⟩ := a
  rw [number_lane,number_lane]

theorem number_move (p : Sheet c) (k : ℤ) : w.number (move k p) = w.number p + k := by
  obtain ⟨m,z,rfl⟩ := w.onto p
  have e : move k (w.lane m z) = w.lane (m+k) z := by simp [move,lane,add_assoc]
  rw [e,number_lane,number_lane,Int.cast_add]

theorem number_onto [Nonempty X] : Function.Surjective w.number := by
  intro i
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective i
  exact ⟨_,w.number_lane m (x,0)⟩

theorem joined [PathConnectedSpace X] (p q : Sheet c) :
    Joined p q ↔ w.number p = w.number q := by
  refine ⟨on_path w.near,?_⟩
  obtain ⟨m,z,rfl⟩ := w.onto p
  obtain ⟨l,u,rfl⟩ := w.onto q
  rw [number_lane,number_lane]
  intro e
  obtain ⟨v,a⟩ := w.cover_lane m l e.symm u
  rw [← a]
  exact (PathConnectedSpace.joined z v).map (w.continuous_lane m)

def indexing [PathConnectedSpace X] : Indexing c n where
  index := w.number
  onto := w.number_onto
  near := w.near
  paths := w.joined
  shift := w.number_move

def origin (i : ZMod n.natAbs) : ℤ := Function.surjInv ZMod.intCast_surjective i

theorem cast_origin (i : ZMod n.natAbs) : ((origin i : ℤ) : ZMod n.natAbs) = i :=
  Function.rightInverse_surjInv ZMod.intCast_surjective i

theorem point (p : Sheet c) : ∃ z, w.lane (origin (w.number p)) z = p := by
  obtain ⟨m,z,rfl⟩ := w.onto p
  exact w.cover_lane _ _ (by rw [cast_origin,w.number_lane]) z

def position (p : Sheet c) : X × ℝ := (w.point p).choose

theorem recover (p : Sheet c) : w.lane (origin (w.number p)) (w.position p) = p :=
  (w.point p).choose_spec

theorem position_lane (h : n ≠ 0) (i : ZMod n.natAbs) (z : X × ℝ) :
    w.position (w.lane (origin i) z) = z := by
  have t := w.recover (w.lane (origin i) z)
  rw [number_lane,cast_origin] at t
  exact (w.lane_embedding h _).injective t

end Winding

end Jones.Arborescent.Pillow.Geometry.Alexander
