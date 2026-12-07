import Proofs.BarNatanIntertwining
import Proofs.KhovanovPivotFiltration

/-!
# The quantum-filtered Bar–Natan complex

In the ordinary circle basis the deformed differential is the sum of
the ordinary differential and a correction of bidegree `(1, 2)`.
The intertwining identity transfers square zero and the canonical
homology coordinate from the idempotent basis.
-/

namespace Jones.Khovanov.BarNatanFiltered

open ConcreteCube BarNatanConcreteSaddles BarNatanBasisChange Pivot
open Linearization (sum sum_congr sum_false)
open FourTailFaces (saddleRule)

variable {n : Nat} {word : BraidWord n}

theorem differential_square (v : Vector (State word)) :
    extendWith deformedRule (extendWith deformedRule v) = zero := by
  have zeroAfter : changeCube (extendWith deformedRule (extendWith deformedRule v)) = zero := by
    rw [changeCube_intertwines, changeCube_intertwines, extendWith_idempotent, extendWith_idempotent,
      BarNatan.differential_square]
  have := congrArg changeCube zeroAfter
  simpa only [changeCube_involutive, changeCube_zero] using this

def complex (word : BraidWord n) : Complex (State word) where
  d := extendWith deformedRule
  map_zero := by funext t; simp [extendWith, zero]
  map_add := by
    intro u v
    funext t
    simp only [extendWith, add, Bool.and_xor_distrib_right, Linearization.sum_xor]
  square_zero := differential_square

/-- Support in quantum degrees at least `q`. -/
def QuantumFiltered (q : Int) (v : Vector (State word)) : Prop :=
  ∀ s, s.bidegree.2 < q → v s = false

private theorem ordinary_edge_bidegree (i : Fin word.length) {s t : State word}
    (h : edgeCoefficient saddleRule i s t = true) : t.bidegree = (s.bidegree.1 + 1, s.bidegree.2) :=
  edge_bidegree i ((mem_edge_iff i s t).mpr ((edgeCoefficient_iff saddleRule i s t).mp h))

private theorem correction_edge_bidegree (i : Fin word.length) {s t : State word}
    (h : edgeCoefficient correctionRule i s t = true) : t.bidegree = (s.bidegree.1 + 1, s.bidegree.2 + 2) := by
  obtain ⟨enabled, raised, coeff⟩ := (edgeCoefficient_iff correctionRule i s t).mp h
  exact correction_bidegree i s t enabled raised coeff

private theorem filtered_extend (rule : Bool → Bool → Bool → Bool → Bool → Bool) (shift : Int)
    (degree : ∀ i (s t : State word), edgeCoefficient rule i s t = true → t.bidegree.2 = s.bidegree.2 + shift)
    {q : Int} {v : Vector (State word)} (hf : QuantumFiltered q v) :
    QuantumFiltered (q+shift) (extendWith rule v) := by
  intro t below
  unfold extendWith
  rw [sum_congr (g := fun _ => false), sum_false]
  intro s _
  rw [sum_congr (g := fun _ => false), sum_false]
  intro i _
  cases h : edgeCoefficient rule i s t
  · simp
  · have gain := degree i s t h
    simp [hf s (by omega)]

theorem ordinary_filtered {q : Int} {v : Vector (State word)} (hf : QuantumFiltered q v) :
    QuantumFiltered q (extendWith saddleRule v) := by
  simpa using filtered_extend saddleRule 0
    (fun i s t h => by simpa using congrArg Prod.snd (ordinary_edge_bidegree i h)) hf

theorem correction_filtered {q : Int} {v : Vector (State word)} (hf : QuantumFiltered q v) :
    QuantumFiltered (q+2) (extendWith correctionRule v) :=
  filtered_extend correctionRule 2 (fun i _ _ h => congrArg Prod.snd (correction_edge_bidegree i h)) hf

/-- The Bar–Natan differential preserves the descending quantum filtration. -/
theorem differential_filtered {q : Int} {v : Vector (State word)} (hf : QuantumFiltered q v) :
    QuantumFiltered q ((complex word).d v) := by
  intro t below
  have d0 := ordinary_filtered hf t below
  have d2 := correction_filtered hf t (by omega)
  change extendWith deformedRule v t = false
  rw [extendWith_deformed, ← extendWith_ordinary]
  simp [add, d0, d2]

/-- On the quantum degree `q` part of the associated graded complex,
the induced differential is the ordinary Khovanov differential. -/
theorem differential_at_filtration {q : Int} {v : Vector (State word)}
    (hf : QuantumFiltered q v) (t : State word) (degree : t.bidegree.2 = q) :
    (complex word).d v t = extendWith saddleRule v t := by
  have d2 := correction_filtered hf t (by omega)
  change extendWith deformedRule v t = _
  rw [extendWith_deformed, ← extendWith_ordinary]
  simp [add, d2]

private theorem chain_forward (v : Vector (State word)) :
    changeCube ((complex word).d v) = (BarNatan.complex word).d (changeCube v) := by
  change changeCube (extendWith deformedRule v) = BarNatan.differential (changeCube v)
  rw [changeCube_intertwines, extendWith_idempotent]

private theorem chain_backward (v : Vector (State word)) :
    changeCube ((BarNatan.complex word).d v) = (complex word).d (changeCube v) := by
  have eq := congrArg changeCube (chain_forward (changeCube v))
  rw [changeCube_involutive, changeCube_involutive] at eq
  exact eq.symm

private def transport {a b : Complex (State word)}
    (chain : ∀ v, changeCube (a.d v) = b.d (changeCube v)) : a.Homology → b.Homology :=
  fun h => Quotient.lift (fun x : a.Cycle => Quotient.mk b.homologySetoid
    ⟨changeCube x.val, by rw [← chain, x.property, changeCube_zero]⟩)
    (by
      rintro x y ⟨w, boundary⟩
      apply Quotient.sound
      refine ⟨changeCube w, ?_⟩
      rw [← chain, boundary, changeCube_add]) h

def toIdempotent : (complex word).Homology → (BarNatan.complex word).Homology := transport chain_forward

def fromIdempotent : (BarNatan.complex word).Homology → (complex word).Homology := transport chain_backward

@[simp] theorem from_to (h : (complex word).Homology) : fromIdempotent (toIdempotent h) = h := by
  refine Quotient.inductionOn h (fun x => ?_)
  change Quotient.mk _ ⟨changeCube (changeCube x.val), _⟩ = Quotient.mk _ x
  congr 1
  exact Subtype.ext (changeCube_involutive x.val)

@[simp] theorem to_from (h : (BarNatan.complex word).Homology) : toIdempotent (fromIdempotent h) = h := by
  refine Quotient.inductionOn h (fun x => ?_)
  change Quotient.mk _ ⟨changeCube (changeCube x.val), _⟩ = Quotient.mk _ x
  congr 1
  exact Subtype.ext (changeCube_involutive x.val)

def canonicalCoefficient (b : Braid) (h : (complex b.word).Homology) : Bool :=
  BarNatan.canonicalCoefficient b (toIdempotent h)

def classOfCoefficient (b : Braid) (value : Bool) : (complex b.word).Homology :=
  fromIdempotent (BarNatan.classOfCoefficient b value)

theorem canonicalCoefficient_classOfCoefficient (b : Braid) (value : Bool) :
    canonicalCoefficient b (classOfCoefficient b value) = value := by
  simp [canonicalCoefficient, classOfCoefficient, BarNatan.canonicalCoefficient_classOfCoefficient]

/-- The usual circle basis represents the canonical class in
homological degree zero, since change of basis fixes the smoothing. -/
theorem canonical_class_homologicalFiltered (b : Braid) (knot : IsKnot b) (weight : Int) :
    (complex b.word).classFiltered (fun s => weight * s.bidegree.1) 0 (classOfCoefficient b true) := by
  let v : Vector (State b.word) := BarNatan.project (fun _ => true)
  have cycle : (BarNatan.complex b.word).d v = zero := BarNatan.project_is_cycle _
  refine ⟨⟨changeCube v, by rw [← chain_backward, cycle, changeCube_zero]⟩, rfl, ?_⟩
  intro t below
  change changeCube v t = false
  unfold changeCube changeResolution
  rw [Linearization.sum_congr (g := fun _ => false), Linearization.sum_false]
  intro s _
  let source : State b.word := ⟨t.bits, s.val, s.property⟩
  have eq : source.bidegree.1 = t.bidegree.1 := rfl
  have notForced : BarNatan.firstFree source ≠ none := by
    intro forced
    have same := BarNatanColoring.eq_canonical_of_knot_of_forced b knot source
      ((BarNatan.firstFree_none_iff source).mp forced)
    rw [same, BarNatanColoring.canonical_homological_degree] at eq
    change weight * t.bidegree.1 < 0 at below
    rw [← eq, Int.mul_zero] at below
    omega
  change (v source && _) = false
  simp [v, BarNatan.project, notForced]

/-- A knot closure has exactly one homology coordinate in the filtered
deformation, expressed in the ordinary circle basis. -/
theorem classOfCoefficient_canonicalCoefficient (b : Braid) (knot : IsKnot b)
    (h : (complex b.word).Homology) : classOfCoefficient b (canonicalCoefficient b h) = h := by
  simp [canonicalCoefficient, classOfCoefficient, BarNatan.classOfCoefficient_canonicalCoefficient b knot]

end Jones.Khovanov.BarNatanFiltered
