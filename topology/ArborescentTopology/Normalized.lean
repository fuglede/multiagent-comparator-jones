import ArborescentTopology.Oriented
import Proofs.ConwayGrade

/-!
# The oriented state sum of a single cycle lies in integral powers of t
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

open Flow
open Raw.FamilyPoly (grade close_track)

theorem tile_grade (b : Bool) : ∀ f : Flow,
    (grade (tile b).raw - 3 * crossingSign b f - Wiring.x.residual f) % 4 = 0 := by
  cases b <;> decide

theorem grade_congruence (d : Diagram) (f : Flow) (a : d.wires.fits f) :
    (grade d.raw - 3 * signedCount d f - d.wires.residual f) % 4 = 0 := by
  induction d generalizing f with
  | horizontal | vertical => rfl
  | tile i => exact tile_grade i f
  | turn d i =>
    obtain ⟨h, r⟩ := d.wires.turn_fit f a
    have := i _ h
    rw [raw, grade, signedCount, wires]
    omega
  | translate k d i =>
    have u : d.wires.fits (Flow.translate k f) ∧
        d.wires.residual (Flow.translate k f) = d.wires.residual f :=
      d.wires.translate_fit _ _ _ a
    have := i _ u.1
    rw [u.2] at this
    exact this
  | sum d e i j =>
    obtain ⟨x, y, z⟩ := d.wires.sum_fit e.wires f a
    have l := i _ x
    have r := j _ y
    rw [raw, grade, signedCount, wires]
    omega

theorem writhe_grade (d e : Diagram) (h : SingleCycle d e) :
    (grade d.raw + grade e.raw + 2 - 3 * writhe d e) % 4 = 0 := by
  obtain ⟨a, b⟩ := Wiring.oriented _ _ h
  have x := grade_congruence _ _ a
  have y := grade_congruence _ _ b
  have t := Wiring.close_fit _ _ h _ a b
  dsimp only [writhe]
  omega

/-- Finite Laurent coefficient list in t for the oriented diagram. -/
def polynomial (d e : Diagram) := readT (jones d.raw e.raw (writhe d e))

theorem oriented_expansion (d e : Diagram) (h : SingleCycle d e) :
    substitute (polynomial d e) = jones d.raw e.raw (writhe d e) :=
  read_back _ (framed _ _ _ _ (close_track _ _).ok (writhe_grade _ _ h))

theorem oriented_coeff (d e : Diagram) (h : SingleCycle d e) {w} (a : Writhe d e w) (k : ℤ) :
    normalized d e w k = coeff (substitute (polynomial d e)) k := by
  rw [normalized_coeff, oriented_expansion _ _ h, (writhe_iff _ _ h _).mp a]

theorem oriented_represents (d e : Diagram) (h : SingleCycle d e) :
    Represents d.raw e.raw (writhe d e) (polynomial d e) :=
  fun _ => by rw [oriented_expansion _ _ h]

theorem substitute_one (v : Poly) (h : ∀ k, coeff v k = if k = 0 then 1 else 0) :
    ∀ n, coeff (substitute v) n = if n = 0 then 1 else 0 := by
  intro n
  have eq (p : Poly) : coeff (substitute p) n = weight p (fun k => if -4*k = n then 1 else 0) := by
    unfold coeff
    induction p with
    | nil => rfl
    | cons h t i => obtain ⟨a, k⟩ := h; rw [substitute, weight, i, weight]
  rw [eq, single _ 1 0 h]
  simp [eq_comm]

theorem detects (d e : Diagram) (h : SingleCycle d e)
    (u : ∀ k, coeff (polynomial d e) k = if k = 0 then 1 else 0) :
    Three.Unknotted (d.close e) :=
  jones_one d e (writhe d e) fun k =>
    (oriented_coeff _ _ h ((writhe_iff _ _ h _).mpr rfl) k).trans (substitute_one _ u k)

theorem gap (d e : Diagram) (h : SingleCycle d e) (u : V.UnitVal (value (polynomial d e)))
    (k : ¬ Three.Unknotted (d.close e)) :
    48 ≤ curvature (polynomial d e) :=
  nontrivial_gap d e (writhe d e) _ (oriented_coeff _ _ h ((writhe_iff _ _ h _).mpr rfl)) u k

end Jones.Arborescent.Pillow.Geometry.Diagram
