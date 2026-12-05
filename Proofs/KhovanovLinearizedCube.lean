import Proofs.KhovanovLinearization
import Proofs.KhovanovConcreteCube
import Proofs.KhovanovPivotBasis

namespace Jones.Khovanov.LinearizedCube

open ConcreteCube Pivot

variable {n : Nat}

def differential (w : BraidWord n) : State w → List (State w) :=
  (cubeSteps w).differential

def complex (w : BraidWord n) : Complex (State w) :=
  Linearization.complex (states w) (states_nodup w) mem_states (differential w)
    (differential_squared_mod_two w)

/-- The executable comparison of cube states decides equality. -/
instance {w : BraidWord n} : DecidableEq (State w) :=
  fun a b => if h : (a == b) = true then isTrue (beq_iff_eq.mp h)
    else isFalse (fun eq => h (beq_iff_eq.mpr eq))

theorem basis_coefficient (w : BraidWord n) (s t : State w) :
    (complex w).d (basis s) t = Linearization.coefficient (differential w s) t :=
  Linearization.extend_basis (states w) (states_nodup w) mem_states (differential w) s t

theorem differential_bidegree {w : BraidWord n} {s t : State w}
    (ht : t ∈ differential w s) : t.bidegree = (s.bidegree.1 + 1, s.bidegree.2) := by
  obtain ⟨i, _, step⟩ := List.mem_flatMap.mp ht
  exact edge_bidegree i step

theorem differential_raises_homological_degree {w : BraidWord n} {s t : State w}
    (ht : t ∈ differential w s) : t.bidegree.1 = s.bidegree.1 + 1 :=
  congrArg Prod.fst (differential_bidegree ht)

theorem complex_raises_homological_degree {w : BraidWord n} {q : Int} {v : Vector (State w)}
    (supported : supportedIn (fun s => s.bidegree.1) q v) :
    supportedIn (fun s => s.bidegree.1) (q + 1) ((complex w).d v) :=
  Linearization.extend_supported (states w) (differential w) (fun s => s.bidegree.1)
    (· + 1) differential_raises_homological_degree supported

private def upDegree (q : Int × Int) : Int × Int := (q.1 + 1, q.2)
private def downDegree (q : Int × Int) : Int × Int := (q.1 - 1, q.2)

private theorem up_down (q : Int × Int) : upDegree (downDegree q) = q := by
  simp [upDegree, downDegree]

private theorem down_up (q : Int × Int) : downDegree (upDegree q) = q := by
  simp [upDegree, downDegree]

theorem complex_bidegree {w : BraidWord n} {q : Int × Int} {v : Vector (State w)}
    (supported : supportedIn State.bidegree q v) :
    supportedIn State.bidegree (q.1 + 1, q.2) ((complex w).d v) :=
  Linearization.extend_supported (states w) (differential w) State.bidegree
    upDegree differential_bidegree supported

theorem nonzero_mem_differential {w : BraidWord n} {s t : State w}
    (h : Linearization.coefficient (differential w s) t = true) :
    t ∈ differential w s := by
  apply Classical.byContradiction
  intro absent
  rw [Linearization.coefficient_count, List.count_eq_zero_of_not_mem absent] at h
  contradiction

/-- Cancel a nonzero entry of the concrete reduced cube over F₂. -/
def pivot {w : BraidWord n} (s t : State w)
    (nonzero : Linearization.coefficient (differential w s) t = true) :
    Entry (complex w) where
  source := s
  target := t
  distinct := by
    intro same
    have h := differential_raises_homological_degree (nonzero_mem_differential nonzero)
    rw [same] at h
    omega
  nonzero := (basis_coefficient w s t).trans nonzero

theorem pivot_adjacent {w : BraidWord n} (s t : State w)
    (nonzero : Linearization.coefficient (differential w s) t = true) :
    (pivot s t nonzero).target.bidegree.1 = (pivot s t nonzero).source.bidegree.1 + 1 :=
  differential_raises_homological_degree (nonzero_mem_differential nonzero)

private theorem pivot_down {w : BraidWord n} (s t : State w)
    (nonzero : Linearization.coefficient (differential w s) t = true) :
    (pivot s t nonzero).source.bidegree = downDegree (pivot s t nonzero).target.bidegree := by
  change s.bidegree = downDegree t.bidegree
  rw [differential_bidegree (nonzero_mem_differential nonzero)]
  exact (down_up s.bidegree).symm

theorem pivot_inclusion_bidegree {w : BraidWord n} (s t : State w)
    (nonzero : Linearization.coefficient (differential w s) t = true)
    {q : Int × Int} {v : Vector (pivot s t nonzero).Surviving}
    (supported : supportedIn (fun a => a.val.bidegree) q v) :
    supportedIn State.bidegree q ((pivot s t nonzero).inclusion v) :=
  (pivot s t nonzero).inclusion_supported State.bidegree upDegree downDegree up_down down_up
    (pivot_down s t nonzero) complex_bidegree supported

theorem pivot_retract_bidegree {w : BraidWord n} (s t : State w)
    (nonzero : Linearization.coefficient (differential w s) t = true)
    {q : Int × Int} {v : Vector (State w)} (supported : supportedIn State.bidegree q v) :
    supportedIn (fun a => a.val.bidegree) q ((pivot s t nonzero).retract v) :=
  (pivot s t nonzero).retract_supported State.bidegree upDegree downDegree up_down down_up
    (pivot_down s t nonzero) complex_bidegree supported

/-- The smaller chain basis has the same quantum Euler coefficients as
the original braid cube after a nonzero pivot is canceled. -/
theorem pivot_euler {w : BraidWord n} (s t : State w)
    (nonzero : Linearization.coefficient (differential w s) t = true) (q : Int) :
    rankEulerCoefficient (((pivot s t nonzero).remaining (states w)).map
      (fun a => a.val.bidegree)) q = reducedChainEulerCoefficient ⟨n, w⟩ q := by
  rw [(pivot s t nonzero).remaining_euler (states w) (states_nodup w)
    (mem_states s) (mem_states t) State.bidegree
    (differential_bidegree (nonzero_mem_differential nonzero)) q]
  exact states_euler ⟨n, w⟩ q

end Jones.Khovanov.LinearizedCube
