import Proofs.KhovanovReduction
import Proofs.KhovanovAdequacy

/-! Even quantum degrees in the ordinary reduced homology of a knot. -/

namespace Jones.Khovanov.Reduction

open ConcreteCube ChainBasis ResolutionComponents SmoothingOrientation

private theorem freeCircles_ofFn {n : Nat} (word : BraidWord n) (bits : Fin word.length → Bool) :
    Adequacy.freeCircles ⟨n,word⟩ (List.ofFn bits) = componentCount (rows word bits) - 1 := by
  unfold Adequacy.freeCircles
  congr 2
  induction word with
  | nil => rfl
  | cons c word ih =>
    rw [List.ofFn_succ]
    change Adequacy.smoothingRow (bits 0) c :: _ = _
    simp only [rows, orientedRows, List.ofFn_succ, List.map_cons]
    congr 1
    · cases hc : c.sign <;> cases hb : bits 0 <;>
        simp [Adequacy.smoothingRow, atCrossing, toRouting, hc, hb]
    · exact ih (fun i => bits i.succ)

/-- Every enhanced resolution of a knot has even reduced quantum degree. -/
theorem state_quantum_even (b : Braid) (knot : IsKnot b) (s : State b.word) :
    s.bidegree.2 % 2 = 0 := by
  have parity := Adequacy.every_vertex_quantumParity b (List.ofFn s.bits) (by simp)
  change (quantumShift b.word ((List.ofFn s.bits).countP (· != false)) +
    (Adequacy.freeCircles b (List.ofFn s.bits) : Int)) % 2 = Adequacy.quantumParity b at parity
  have height : (List.ofFn s.bits).countP (· != false) = codeHeight s.bits := by
    unfold codeHeight
    apply List.countP_congr
    intro x _
    cases x <;> rfl
  rw [height, Adequacy.quantumParity_knot b knot] at parity
  obtain ⟨_, member, _, _⟩ := marked_vertex_unique_block (rows b.word s.bits)
  have positive : 0 < componentCount (rows b.word s.bits) := by
    rw [← closedComponents_length]
    exact List.length_pos_of_mem member
  have circles := freeCircles_ofFn b.word s.bits
  change Adequacy.freeCircles b (List.ofFn s.bits) = _ at circles
  rw [circles] at parity
  change (quantumShift b.word (codeHeight s.bits) + labelDegree s.labels) % 2 = 0
  rw [labelDegree_eq_of_resolution (rows b.word s.bits) s.valid]
  omega

private theorem reduceWithin_degree_subset (fuel : Nat) (c : FiniteComplex)
    (bound : c.nodes.length ≤ fuel) : (reduceWithin fuel c bound).terminal.degreeTable ⊆ c.degreeTable := by
  induction fuel generalizing c with
  | zero =>
    rw [reduceWithin]
    split
    · exact fun _ h => h
    · rename_i e found
      have size := c.remove_length e
      omega
  | succ fuel ih =>
    rw [reduceWithin]
    split
    · exact fun _ h => h
    · rename_i e found
      have shorter : (c.remove e).nodes.length ≤ fuel := by have size := c.remove_length e; omega
      intro g member
      obtain ⟨index,_,rfl⟩ := List.mem_map.mp (ih (c.remove e) shorter member)
      exact List.mem_map_of_mem (c.complete index.val)

/-- The surviving ordinary homology generators retain even quantum degree. -/
theorem homology_degree_quantum_even (b : Braid) (knot : IsKnot b) {g : Int × Int}
    (member : g ∈ homologyDegrees b) : g.2 % 2 = 0 := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp (reduceWithin_degree_subset _ _ _ member)
  exact state_quantum_even b knot s

end Jones.Khovanov.Reduction
