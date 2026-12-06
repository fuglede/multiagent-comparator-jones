import Proofs.KhovanovIntegralIdempotents
import Proofs.KhovanovRationalBarNatanSquare

namespace Jones.Khovanov.IntegralIdempotents

open ConcreteCube SaddleEnumeration BarNatanConcreteSaddles ResolutionComponents
open BraidCubeDifferential (leftSource rightSource)
open FourTailFaces (saddleRule)
open BarNatanLocalAlgebra (mergeCorrection splitCorrection)
open BasepointSaddle (ordinaryMerge ordinarySplit integralMergeCorrection integralSplitCorrection)

variable {n : Nat} {word : BraidWord n}

def localRule (isSplit xa xb ya yb : Bool) : Int :=
  if isSplit then split xa ya yb else merge xa xb ya

theorem localRule_expansion (isSplit xa xb ya yb : Bool) :
    localRule isSplit xa xb ya yb =
      (if saddleRule isSplit xa xb ya yb then 1 else 0) +
      (if correctionRule isSplit xa xb ya yb then (if isSplit then -1 else 1) else 0) := by
  cases isSplit <;> cases xa <;> cases xb <;> cases ya <;> cases yb <;> decide

def keepsPassive (r : ResolvedRows n) (a b : Vertex) (u v : Vertex → Bool) : Bool :=
  (closedVertices n r.length).all (fun x => sameCircle r a x || sameCircle r b x || (u x == v x))

def preservesPassive (i : Fin word.length) (s t : State word) : Bool :=
  keepsPassive (rows word s.bits) (leftSource word i) (rightSource word i) s.color t.color

/-- The monomial matrix entry at H = 1, with the cube orientation sign
and the negative correction for a split. -/
noncomputable def signedEdge (i : Fin word.length) (s t : State word) : Int := by
  classical
  exact if s.bits i = false ∧ t.bits = raise s.bits i ∧ preservesPassive i s t = true then
    let a := leftSource word i
    let b := rightSource word i
    CubeSigns.edgeSign s.bits i * localRule (splitAt i s) (s.color a) (s.color b) (t.color a) (t.color b)
  else 0

private theorem edgeCoefficient_passive (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (i : Fin word.length) (s t : State word) :
    edgeCoefficient rule i s t = true ↔
      s.bits i = false ∧ t.bits = raise s.bits i ∧ preservesPassive i s t = true ∧
      rule (splitAt i s) (s.color (leftSource word i)) (s.color (rightSource word i))
        (t.color (leftSource word i)) (t.color (rightSource word i)) = true := by
  rw [edgeCoefficient_iff]
  simp only [localCoefficient, allowedWith, Bool.and_eq_true, splitAt, preservesPassive, keepsPassive]
  exact ⟨fun ⟨enabled,bits,localRule,passive⟩ => ⟨enabled,bits,passive,localRule⟩,
    fun ⟨enabled,bits,passive,localRule⟩ => ⟨enabled,bits,localRule,passive⟩⟩

private theorem count_ordinary (i : Fin word.length) (s t : State word) :
    ((UnreducedCube.edge i (s,true)).count (t,true) : Int) =
      if edgeCoefficient saddleRule i s t then 1 else 0 := by
  have on : (t,true) ∈ UnreducedCube.edge i (s,true) ↔ edgeCoefficient saddleRule i s t = true := by
    rw [UnreducedCube.mem_edge_iff, edgeCoefficient_iff]
    simp only [UnreducedCube.color_marked, allowed, localCoefficient]
  by_cases h : edgeCoefficient saddleRule i s t = true
  · rw [(UnreducedCube.edge_nodup i (s,true)).count_of_mem (on.mpr h), ite_eq_left h]
    rfl
  · rw [List.count_eq_zero_of_not_mem (fun member => h (on.mp member)), ite_eq_right h]
    rfl

/-- The local signed rule gives exactly the existing reduced integral
edge count and its first Bar–Natan correction. -/
theorem signedEdge_eq_integral (i : Fin word.length) (s t : State word) :
    signedEdge i s t = CubeSigns.edgeSign s.bits i * ((UnreducedCube.edge i (s,true)).count (t,true) : Int) +
      UnreducedCube.signedReducedCorrectionCoefficient i s t := by
  classical
  rw [count_ordinary]
  unfold signedEdge UnreducedCube.signedReducedCorrectionCoefficient
  change _ = _ + CubeSigns.edgeSign s.bits i * (if splitAt i s then -1 else 1) *
    (if edgeCoefficient correctionRule i s t then 1 else 0)
  simp only [edgeCoefficient_passive]
  by_cases edge : s.bits i = false ∧ t.bits = raise s.bits i ∧ preservesPassive i s t = true
  · rcases edge with ⟨enabled,bits,passive⟩
    simp only [enabled, bits, passive, true_and, ite_true, localRule_expansion, Int.mul_add]
    split <;> simp only [Int.mul_one, Int.mul_zero] <;> split <;> simp only [Int.mul_one, Int.mul_zero]
  · have off (p : Prop) : ¬ (s.bits i = false ∧ t.bits = raise s.bits i ∧ preservesPassive i s t = true ∧ p) :=
      fun h => edge ⟨h.1,h.2.1,h.2.2.1⟩
    simp only [edge, off, ite_false, Int.mul_zero, Int.add_zero]

theorem signedEdge_on (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    signedEdge i s t = (if preservesPassive i s t then CubeSigns.edgeSign s.bits i else 0) *
      localRule (splitAt i s) (s.color (leftSource word i)) (s.color (rightSource word i))
        (t.color (leftSource word i)) (t.color (rightSource word i)) := by
  simp only [signedEdge, enabled, raised, true_and]
  split <;> simp only [Int.zero_mul]

theorem signedEdge_off (i : Fin word.length) (s t : State word)
    (disabled : ¬ (s.bits i = false ∧ t.bits = raise s.bits i)) : signedEdge i s t = 0 := by
  exact ite_eq_right (fun h => disabled ⟨h.1,h.2.1⟩)

end Jones.Khovanov.IntegralIdempotents
