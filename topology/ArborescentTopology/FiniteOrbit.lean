import ArborescentTopology.ProjectionTheorem

/-!
# The finite orbit of a tangle under cost-free changes of marking
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Listing

open Topology unitInterval Ball SumBall Screen Insertion

attribute [local irreducible] Ball.pt wedge slice embed

abbrev Boxes := Set (Set Ball)

def spin (A : Set Ball) := action M.turn ⟨0,0⟩ A
def shift (k : V) (A : Set Ball) := action M.one k A

theorem spin_spin (A) : spin (spin A) = A := by
  have e : onSphere (R := ℝ) ⟨M.turn.mul M.turn, ⟨0,0⟩⟩ = id := by
    funext p
    obtain ⟨z,rfl⟩ := projection.surjective p
    change proj (affine _ z) = proj z
    exact proj_eq.mpr ⟨⟨0,0⟩,Or.inr (by simp [affine, linear, M.mul, M.turn, Pillow.shift, neg, period])⟩
  rw [spin,spin,action_comp]
  change applyMap (onSphere ⟨M.turn.mul M.turn, ⟨0,0⟩⟩) A = _
  rw [e,applyMap_id]

theorem spin_shift (k : V) (A) : spin (shift k A) = shift (M.turn.act k) (spin A) := by
  rw [spin,shift,shift,spin,action_comp,action_comp]
  simp [M.mul,M.one,M.plus,M.act]

theorem shift_shift (l k : V) (A) : shift l (shift k A) = shift (M.plus k l) A := by
  rw [shift,shift,action_comp]
  simp [shift, M.plus,M.act,M.one,M.mul]

theorem spin_flat : spin flat = vertical := by
  change action _ _ (slope ⟨1,0⟩) = _
  rw [action_slope M.turn _ _ (by decide)]
  exact slope_sign (Or.inr rfl)

theorem spin_vertical : spin vertical = flat := by rw [← spin_flat,spin_spin]

theorem shift_vertical (k : V) : shift k vertical = vertical :=
  action_slope _ _ ⟨0,1⟩ (by decide)

theorem turn_eq (A : Set Ball) (k : V) : action M.turn k A = shift k (spin A) := by
  rw [Diagram.translate_action A M.turn k ⟨0,0⟩]
  simp only [Int.sub_zero]; rfl

theorem canonical_shift (k) (A) : ∃ u v, shift k A = shift (shiftBy u v) A := by
  obtain ⟨u,v,e⟩ := shift_reduce k
  exact ⟨u,v,e A⟩

def orbit (S : Boxes) : Boxes := {A | ∃ B ∈ S, ∃ k, A = shift k B ∨ A = shift k (spin B)}

variable {S : Boxes} {A : Set Ball}

theorem finite_orbit (f : S.Finite) : (orbit S).Finite := by
  let L : Boxes := S ∪ spin '' S
  let g (z : Set Ball × Bool × Bool) := shift (shiftBy z.2.1 z.2.2) z.1
  have h : L.Finite := f.union (f.image spin)
  refine ((h.prod (Set.finite_univ (α := Bool × Bool))).image g).subset ?_
  rintro _ ⟨B,b,k,rfl | rfl⟩
  · obtain ⟨u,v,e⟩ := canonical_shift k B
    exact ⟨(B,u,v), ⟨Or.inl b,Set.mem_univ _⟩, e.symm⟩
  obtain ⟨u,v,e⟩ := canonical_shift k (spin B)
  exact ⟨(spin B,u,v), ⟨Or.inr ⟨_,b,rfl⟩, Set.mem_univ _⟩,e.symm⟩

theorem include_orbit (h : A ∈ S) : A ∈ orbit S := ⟨A,h,⟨0,0⟩,Or.inl (action_id A).symm⟩

theorem orbit_shift (h : A ∈ orbit S) (k : V) : shift k A ∈ orbit S := by
  obtain ⟨B,b,t,rfl | rfl⟩ := h
  · exact ⟨B,b,_,Or.inl (shift_shift ..)⟩
  exact ⟨B,b,_,Or.inr (shift_shift ..)⟩

theorem orbit_spin (h : A ∈ orbit S) : spin A ∈ orbit S := by
  obtain ⟨B,b,t,rfl | rfl⟩ := h
  · exact ⟨B,b,_,Or.inr (spin_shift ..)⟩
  rw [spin_shift,spin_spin]
  exact ⟨B,b,_,Or.inl rfl⟩

end Jones.Arborescent.Pillow.Geometry.Listing
