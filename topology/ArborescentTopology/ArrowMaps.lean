import ArborescentTopology.Signs

/-!
# The boundary-arrow rules agree with the homeomorphisms of the marked sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

open Ball SumBall

abbrev Port := Bool × Bool

def corner (z : Port) := pt 1 (mark z)

theorem corner_injective : Function.Injective corner := by
  intro z w e
  exact mark_injective ((pt_eq.mp e).2.resolve_left one_ne_zero)

def spin (z : Port) : Port := (z.2, !z.1)

theorem spin_mark (z : Port) :
    onSphere ⟨M.turn, ⟨0, 1⟩⟩ (mark z) = mark (spin z) := by
  change onSphere _ (front (bit z.1 : ℝ) (bit z.2 : ℝ)) =
    front (bit z.2 : ℝ) (bit (!z.1) : ℝ)
  rw [(Pillow.quarter _ _).1]
  rcases z with ⟨a,b⟩
  cases a <;> simp [bit]

def toggle (u a : Bool) := if u then !a else a

def shiftPort (u v : Bool) (z : Port) : Port := (toggle u z.1, toggle v z.2)

private theorem add_bit (k : ℤ) (a : Bool) :
    ∃ n : ℤ, (bit a : ℝ) + k = (bit (toggle (k%2 == 1) a) : ℝ) + 2*n := by
  by_cases e : k%2 = 1
  · have t : k = 1 + 2 * (k/2) := by omega
    have s : (k : ℝ) = 1 + 2 * ((k/2 : ℤ) : ℝ) := by exact_mod_cast t
    cases a
    · exact ⟨k/2, by simp [toggle, e, bit, s]⟩
    · exact ⟨k/2+1, by simp [toggle, e, bit]; linarith⟩
  · have t : k = 2 * (k/2) := by omega
    have s : (k : ℝ) = 2 * ((k/2 : ℤ) : ℝ) := by exact_mod_cast t
    exact ⟨k/2, by simp [toggle, e, s]⟩

theorem shift_mark (k : V) (z : Port) :
    onSphere ⟨M.one, k⟩ (mark z) = mark (shiftPort (k.q%2 == 1) (k.p%2 == 1) z) := by
  obtain ⟨i, a⟩ := add_bit k.q z.1
  obtain ⟨j, b⟩ := add_bit k.p z.2
  change proj (affine ⟨M.one, k⟩ ((bit z.1 : ℝ), (bit z.2 : ℝ))) = proj _
  refine proj_eq.mpr ⟨⟨i, j⟩, Or.inl ?_⟩
  simpa [affine, shift, linear, M.one, period, shiftPort] using And.intro a b

def Flow.arrow (f : Flow) (z : Port) :=
  let v := if z.1 then f.2 else f.1
  if z.2 then v.2 else v.1

theorem turn_arrow (f : Flow) (z : Port) : f.pullTurn.arrow z = f.arrow (spin z) := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem shift_arrow (f : Flow) (k : V) (z : Port) :
    (Flow.translate k f).arrow z = f.arrow (shiftPort (k.q%2 == 1) (k.p%2 == 1) z) := by
  unfold Flow.translate
  rcases z with ⟨a,b⟩
  cases (k.q%2 == 1) <;> cases (k.p%2 == 1) <;> cases a <;> cases b <;> rfl

theorem reflection_arrow (f : Flow) (i b : Bool) :
    mirror (corner (i,b)) = corner (!i,b) ∧ f.mate.arrow (i,b) = !(f.arrow (!i,b)) := by
  constructor
  · rw [corner, corner, coneMap_pt, ← disk_mark, reflect_disk, disk_mark]
  · cases i <;> cases b <;> rfl

theorem seam_arrow (a b s : Bool × Bool) (i : Bool) :
    embed false (corner (true,i)) = embed true (corner (false,i)) ∧
    Flow.arrow (a,s) (true,i) = !(Flow.arrow (Flow.rev s,b) (false,i)) := by
  refine ⟨(ends false i).2.trans (ends true i).2.symm, ?_⟩
  cases i <;> simp [Flow.arrow, Flow.rev]

end Jones.Arborescent.Pillow.Geometry.Diagram
