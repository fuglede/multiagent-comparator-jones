import ArborescentTopology.Flow

/-!
# Compatible boundary arrows and the signed crossing count
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

open Flow

/-- Arrows are reversed across a seam. The seam choice is unrestricted
in the sum rule, so this definition does not use a wiring calculation. -/
inductive Oriented : Diagram → Flow → ℤ → Prop
  | horizontal {f} : Wiring.h.fits f → Oriented .horizontal f 0
  | vertical {f} : Wiring.v.fits f → Oriented .vertical f 0
  | tile {f} (i) : Wiring.x.fits f → Oriented (.tile i) f (crossingSign i f)
  | turn {d f w} : Oriented d (pullTurn f) w → Oriented (.turn d) f w
  | translate {d f w} (k) : Oriented d (Flow.translate k f) w → Oriented (.translate k d) f w
  | sum {d e a b s u v} : Oriented d (a, s) u → Oriented e (Flow.rev s, b) v →
      Oriented (.sum d e) (a, b) (u+v)

def signedCount : Diagram → Flow → ℤ
  | .horizontal, _ | .vertical, _ => 0
  | .tile i, f => crossingSign i f
  | .turn d, f => signedCount d (pullTurn f)
  | .translate k d, f => signedCount d (Flow.translate k f)
  | .sum d e, f => signedCount d (left d.wires e.wires f) + signedCount e (right d.wires e.wires f)

theorem signed_reverse (d : Diagram) (f : Flow) : signedCount d (opposite f) = signedCount d f := by
  induction d generalizing f with
  | horizontal | vertical => rfl
  | tile i => exact reverse_sign i f
  | turn _ i => exact i (pullTurn f)
  | translate k d i => rw [signedCount, reverse_translate, i, signedCount]
  | sum d e i j =>
    rw [signedCount, signedCount, (reverse_cut ..).1, (reverse_cut ..).2, i, j]

theorem orient (d : Diagram) (f : Flow) (a : d.wires.fits f) :
    Oriented d f (signedCount d f) := by
  induction d generalizing f with
  | horizontal => exact .horizontal a
  | vertical => exact .vertical a
  | tile i => exact .tile i a
  | turn d i => exact .turn (i _ (d.wires.turn_fit _ a).1)
  | translate k d i => exact .translate k (i _ (d.wires.translate_fit _ _ _ a).1)
  | sum d e i j =>
    obtain ⟨l, r, _⟩ := d.wires.sum_fit e.wires f a
    exact .sum (i _ l) (j _ r)

theorem seam_forced (p q : Wiring) (a : p.join q ≠ .ring) :
    ∀ (f : Flow) (s : Bool × Bool), p.fits (f.1, s) → q.fits (Flow.rev s, f.2) →
      (p.join q).fits f ∧ s = seam p q f := by
  cases p <;> cases q <;> first | decide | exact (a rfl).elim

theorem turn_back (p : Wiring) : ∀ f : Flow, p.fits (pullTurn f) → p.rotate.fits f := by
  cases p <;> decide

theorem flip_back (p : Wiring) (a b : Bool) : ∀ f : Flow, p.fits (pull a b f) → p.fits f := by
  cases p <;> cases a <;> cases b <;> decide

theorem Oriented.determined {d : Diagram} {f w} (a : Oriented d f w) (h : d.wires ≠ .ring) :
    d.wires.fits f ∧ w = signedCount d f := by
  induction a with
  | horizontal a | vertical a | tile _ a => exact ⟨a, rfl⟩
  | @translate d f w k _ i =>
    obtain ⟨u, v⟩ := i h
    exact ⟨flip_back d.wires _ _ _ u, v⟩
  | @turn d f w _ i =>
    obtain ⟨u, v⟩ := i (fun e => h (by rw [wires, e]; rfl))
    exact ⟨turn_back _ _ u, v⟩
  | @sum d e a b s u v _ _ i j =>
    have t : d.wires.join e.wires ≠ .ring := h
    obtain ⟨l, r⟩ := i (fun z => t (by rw [z]; rfl))
    obtain ⟨m, n⟩ := j (fun z => t (by rw [z]; cases d.wires <;> rfl))
    obtain ⟨k, rfl⟩ := seam_forced _ _ t (a,b) s l m
    exact ⟨k, congrArg₂ Int.add r n⟩

def Writhe (d e : Diagram) (w : ℤ) : Prop :=
  ∃ (f : Flow) (u v : ℤ), Oriented d f u ∧ Oriented e (mate f) v ∧ u+v = w

def writhe (d e : Diagram) :=
  let f := d.wires.arrows e.wires
  d.signedCount f + e.signedCount (mate f)

theorem writhe_iff (d e : Diagram) (h : SingleCycle d e) (w : ℤ) :
    Writhe d e w ↔ w = writhe d e := by
  constructor
  · rintro ⟨f, u, v, a, b, rfl⟩
    obtain ⟨i, rfl⟩ := a.determined h.1
    obtain ⟨j, rfl⟩ := b.determined h.2.1
    rcases Wiring.unique _ _ h _ i j with rfl | rfl
    · rfl
    rw [signed_reverse, show ∀ f : Flow, mate (opposite f) = opposite (mate f) from fun _ => rfl,
      signed_reverse]
    rfl
  rintro rfl
  obtain ⟨a, b⟩ := Wiring.oriented _ _ h
  exact ⟨_, _, _, d.orient _ a, e.orient _ b, rfl⟩

end Jones.Arborescent.Pillow.Geometry.Diagram
