import ArborescentTopology.FiniteCaps

/-!
# Finitely many open representatives at bounded positive crossing cost
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Listing

open Topology unitInterval Ball SumBall Screen Insertion

open Diagram (Wiring)
open Redraw

def Blank (d : Diagram) :=
  (d.wires = .h ∧ Relative d.realize flat) ∨ (d.wires = .v ∧ Relative d.realize vertical)

theorem zero_count {d : Diagram} (h : d.wires ≠ .ring) (z : d.count = 0) : Blank d := by
  induction d with
  | horizontal => exact Or.inl ⟨rfl,.refl _⟩
  | vertical => exact Or.inr ⟨rfl,.refl _⟩
  | tile => contradiction
  | translate k d ih =>
    rcases ih h z with ⟨a,b⟩ | ⟨a,b⟩
    · have r := action_relative b M.one k (by decide)
      rw [shift_flat] at r
      exact Or.inl ⟨a,r⟩
    have r := action_relative b M.one k (by decide)
    exact Or.inr ⟨a,(shift_vertical k) ▸ (show Relative _ (shift k vertical) from r)⟩
  | turn d ih =>
    have e : d.wires ≠ .ring := fun k => h (by rw [Diagram.wires,k];rfl)
    rw [Diagram.wires] at h
    rcases ih e z with ⟨a,b⟩ | ⟨a,b⟩
    · have r := action_relative b M.turn ⟨0,1⟩ (by decide)
      rw [turn_eq flat,spin_flat,shift_vertical] at r
      exact Or.inr ⟨by rw [Diagram.wires,a];rfl,r⟩
    have r := action_relative b M.turn ⟨0,1⟩ (by decide)
    rw [turn_eq vertical,spin_vertical,show shift ⟨0,1⟩ flat = _ from shift_flat _] at r
    exact Or.inl ⟨by rw [Diagram.wires,a];rfl,r⟩
  | sum d e ih jh =>
    rw [Diagram.wires] at h
    rw [Diagram.count] at z
    have k := ih (fun q => h (by rw [q]; rfl)) (by omega)
    have l := jh (fun q => h (by rw [q]; cases d.wires <;> rfl)) (by omega)
    rcases k with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases l with ⟨f,g⟩ | ⟨f,g⟩
    · exact Or.inl ⟨by rw [Diagram.wires,a,f];rfl,(join_relative b g).trans
        (neutral collared_flat).symm⟩
    · exact Or.inr ⟨by rw [Diagram.wires,a,f];rfl,(join_relative b g).trans
        (remove_flat vertical_collared true)⟩
    · exact Or.inr ⟨by rw [Diagram.wires,a,f];rfl,(join_relative b g).trans
        (neutral vertical_collared).symm⟩
    · exact (h (by rw [a,f];rfl)).elim

def Rep (S : Boxes) (d : Diagram) :=
  ∃ A, Collared A ∧ Shape S d.wires A ∧ Relative d.realize A

def Covers (S : Boxes) (n : ℕ) :=
  ∀ d : Diagram, d.wires ≠ .ring → d.count ≤ n → ∃ A ∈ S, Collared A ∧ Relative d.realize A

variable {S : Boxes} {d e : Diagram}

theorem Rep.shifted (a : Rep S d) (k) : Rep S (d.translate k) := by
  obtain ⟨A,u,h,b⟩ := a
  exact ⟨shift k A,u.marking _ _ (by decide),h.shifted k,action_relative b _ _ (by decide)⟩

theorem Rep.turn (a : Rep S d) : Rep S d.turn := by
  obtain ⟨A,u,h,b⟩ := a
  have t := action_relative b M.turn ⟨0,1⟩ (by decide)
  rw [turn_eq A] at t
  exact ⟨_,(u.marking M.turn ⟨0,0⟩ (by decide)).marking M.one _ (by decide),
    h.spun.shifted _,t⟩

theorem Rep.right (a : Rep S d) (z : Blank e) (h : d.wires.join e.wires ≠ .ring) :
    Rep S (d.sum e) := by
  obtain ⟨A,u,f,b⟩ := a
  rcases z with ⟨r,t⟩ | ⟨r,t⟩
  · have m : (d.sum e).wires = d.wires := by rw [Diagram.wires,r]; cases d.wires <;> rfl
    exact ⟨_,u,m.symm ▸ f,(join_relative b t).trans (neutral u).symm⟩
  have g : d.wires ≠ .v := fun k => h (by rw [k,r];rfl)
  have m : (d.sum e).wires = .v := by
    rw [Diagram.wires,r]
    rw [r] at h
    cases p : d.wires <;> first | rfl | exact (h (by rw [p];rfl)).elim
  obtain ⟨B,k,v,w⟩ := f.close u g false
  exact ⟨_,k,m.symm ▸ v,(join_relative b t).trans w⟩

theorem Rep.left (a : Rep S d) (z : Blank e) (h : e.wires.join d.wires ≠ .ring) :
    Rep S (e.sum d) := by
  obtain ⟨A,u,f,b⟩ := a
  rcases z with ⟨r,t⟩ | ⟨r,t⟩
  · have m : (e.sum d).wires = d.wires := by rw [Diagram.wires,r]; cases d.wires <;> rfl
    exact ⟨_,u,m.symm ▸ f,(join_relative t b).trans (remove_flat u true)⟩
  have g : d.wires ≠ .v := fun k => h (by rw [k,r];rfl)
  have m : (e.sum d).wires = .v := by
    rw [Diagram.wires,r]
    rw [r] at h
    cases p : d.wires <;> first | rfl | exact (h (by rw [p];rfl)).elim
  obtain ⟨B,k,v,w⟩ := f.close u g true
  exact ⟨_,k,m.symm ▸ v,(join_relative t b).trans w⟩

end Jones.Arborescent.Pillow.Geometry.Listing
