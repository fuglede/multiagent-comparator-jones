import ArborescentTopology.FiniteOrbit

/-!
# Absorbing repeated crossingless caps without adding to the orbit
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Listing

open Topology unitInterval Ball SumBall Screen Insertion

open Diagram (Wiring)

variable {A J B : Set Ball} {S : Boxes} {w : Wiring}

def Tied (A : Set Ball) := ∃ J, OneStrand J ∧ Relative A J

theorem Tied.shifted (h : Tied A) (k) : Tied (shift k A) := by
  obtain ⟨J,j,r⟩ := h
  exact ⟨_, j.shift k, action_relative r _ _ (by decide)⟩

theorem Tied.cap (a : Collared A) (i : Bool) : Tied (spin (attach i vertical A)) := by
  obtain ⟨J,k,j,h⟩ := turn_attach a i
  rw [turn_eq] at h
  have t := (show Tied (shift k (spin (attach i vertical A))) from ⟨J,j,h⟩).shifted ⟨-k.q,-k.p⟩
  rw [shift_shift,show M.plus k ⟨-k.q,-k.p⟩ = ⟨0,0⟩ by simp [M.plus]] at t
  exact (show shift ⟨0,0⟩ (spin (attach i vertical A)) = _ from action_id _ ) ▸ t

theorem remove_flat (a : Collared A) (i : Bool) : Relative (attach i flat A) A := by
  cases i
  · exact (neutral a).symm
  have m : Collared (mirror '' A) := a.cone reflect (by
    change reflect '' {p : Boundary | Path.Corner p} = {p | Path.Corner p}
    rw [← corners_lines, reflected_lines]
    rfl)
  have v := (neutral m).coneMap_image reflect
  change Relative (mirror '' (mirror '' A)) (mirror '' join (mirror '' A) flat) at v
  rw [Resolution.mirror_join, mirror_mirror, show mirror '' flat = flat from
    Resolution.mirror_basic false] at v
  exact v.symm

theorem single_cap (a : Tied A) (i : Bool) :
    ∃ k, Relative (attach i vertical A) (spin (shift k A)) := by
  obtain ⟨J,j,r⟩ := a
  obtain ⟨u,l,h⟩ := pull_attachment collared_flat j i M.turn (by decide) ⟨0,0⟩
  rw [show action M.turn ⟨0,0⟩ flat = _ from spin_flat] at h
  have d := (remove_flat (j.shift l).1 u).trans (action_relative r.symm M.one l (by decide))
  exact ⟨l,(relative_attach (.refl _) r i).trans (h.trans (action_relative d _ _ (by decide)))⟩

def capped (S : Boxes) : Boxes :=
  (fun z : Set Ball × Bool => attach z.2 vertical z.1) '' (orbit S ×ˢ Set.univ)

def hull (S : Boxes) : Boxes := orbit S ∪ orbit (capped S)

theorem finite_hull (h : S.Finite) : (hull S).Finite :=
  (finite_orbit h).union (finite_orbit (((finite_orbit h).prod Set.finite_univ).image _))

inductive Shape (S : Boxes) : Wiring → Set Ball → Prop
  | start {w : Wiring} {A : Set Ball} (h : A ∈ orbit S) : Shape S w A
  | horizontal {A : Set Ball} (h : A ∈ orbit (capped S)) (t : Tied A) : Shape S .h A
  | vertical {A : Set Ball} (h : A ∈ orbit (capped S)) (t : Tied (spin A)) : Shape S .v A

theorem Shape.mem (a : Shape S w A) : A ∈ hull S := by
  cases a with
  | start h => exact Or.inl h
  | horizontal h _ | vertical h _ => exact Or.inr h

theorem Shape.shifted (a : Shape S w A) (k : V) : Shape S w (shift k A) := by
  cases a with
  | start h => exact .start (orbit_shift h k)
  | horizontal h t => exact .horizontal (orbit_shift h k) (t.shifted k)
  | vertical h t =>
    apply Shape.vertical (orbit_shift h k)
    rw [spin_shift]
    exact t.shifted _

theorem Shape.spun (a : Shape S w A) : Shape S w.rotate (spin A) := by
  cases a with
  | start h => exact .start (orbit_spin h)
  | horizontal h t => exact .vertical (orbit_spin h) (by rwa [spin_spin])
  | vertical h t => exact .horizontal (orbit_spin h) t

theorem Shape.close (a : Shape S w A) (c : Collared A) (g : w ≠ .v) (i : Bool) :
    ∃ B, Collared B ∧ Shape S .v B ∧ Relative (attach i Screen.vertical A) B := by
  cases a with
  | start h =>
    have e : attach i Screen.vertical A ∈ capped S := ⟨(A,i),⟨h,Set.mem_univ _⟩,rfl⟩
    exact ⟨_,collared_attach vertical_collared c i,
      .vertical (include_orbit e) (Tied.cap c i),.refl _⟩
  | horizontal h t =>
    obtain ⟨k,r⟩ := single_cap t i
    exact ⟨spin (shift k A),(c.marking M.one k (by decide)).marking M.turn ⟨0,0⟩ (by decide),
      .vertical (orbit_spin (orbit_shift h k)) (by rw [spin_spin]; exact t.shifted _),r⟩
  | vertical => exact (g rfl).elim

end Jones.Arborescent.Pillow.Geometry.Listing
