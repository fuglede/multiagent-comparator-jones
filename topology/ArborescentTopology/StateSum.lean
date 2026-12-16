import ArborescentTopology.OpenStates

/-!
# The Kauffman state sum using connected components in the round sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

/-- Against an arbitrary test of A-exponents, sum over all crossing choices.
The loop exponent uses the topology of the actual smoothed subset. -/
def evaluate (d e : Diagram) (f : Test) (n : ℤ) : ℤ :=
  ∑ s : d.State, ∑ t : e.State,
    circles (Resolution.count (smoothing d e s t) - 1) f (n + d.power s + e.power t)

/-- Coefficient at A^k in the unnormalized state sum. -/
def stateSum (d e : Diagram) (k : ℤ) : ℤ :=
  evaluate d e (fun n => if n = k then 1 else 0) 0

/-- Coefficient at A^k after multiplication by (-A³)^(-w). -/
def normalized (d e : Diagram) (w k : ℤ) : ℤ :=
  parity w * evaluate d e (fun n => if n = k then 1 else 0) (-3*w)

theorem close_channels (f : Test) (p : Pairing) (i : Bool) (m : ℕ) :
    circles m (pick (top p f) (bottom p f) i) =
    ways p (circles m (pick (circles 1 f) f i)) (circles m (pick f (circles 1 f) i)) := by
  rw [circles_step]
  cases i <;> exact circles_ways m p _ _

theorem close_loops (f : Test) (i j : Bool) (m k : ℕ) :
    circles k (pick (circles m (pick (circles 1 f) f i)) (circles m (pick f (circles 1 f) i)) j) =
    circles (m+k+closing i j-1) f := by
  have a : 1 ≤ closing i j := by cases i <;> cases j <;> decide
  rw [show m+k+closing i j-1 = k+(m+(closing i j-1)) by omega, circles_add, circles_add]
  cases i <;> cases j <;> rfl

theorem expansion (d e : Diagram) (f : Test) (n : ℤ) :
    evaluate d e f n = act (closed d.raw e.raw) f n := by
  change _ = act (Moves.close (bracket d.raw) (bracket e.raw)) f n
  rw [pair_act, open_expansion]
  apply Finset.sum_congr rfl
  intro s _
  rw [close_channels, open_expansion]
  apply Finset.sum_congr rfl
  intro t _
  rw [close_loops, (smoothing_components d e s t).2]

theorem stateSum_coeff (d e : Diagram) (k : ℤ) :
    stateSum d e k = coeff (closed d.raw e.raw) k := by
  rw [stateSum, expansion]
  simp [act, coeff]

theorem normalized_coeff (d e : Diagram) (w k : ℤ) :
    normalized d e w k = coeff (jones d.raw e.raw w) k := by
  rw [normalized, expansion, coeff, jones, weight_times]
  rfl

theorem monomial_detection (d e : Diagram) (a k : ℤ) (u : V.UnitVal a)
    (h : ∀ n, stateSum d e n = if n = k then a else 0) :
    Three.Unknotted (d.close e) :=
  signed_monomial d e ⟨a, k, u, fun n => (stateSum_coeff d e n).symm.trans (h n)⟩

theorem jones_one (d e : Diagram) (w : ℤ)
    (h : ∀ n, normalized d e w n = if n = 0 then 1 else 0) :
    Ambient (d.close e) (Three.Equator (m := Three.euclidean)) :=
  transport (Three.circle_sound (Moves.jones_one _ _ w
    (fun n => (normalized_coeff d e w n).symm.trans (h n))))

theorem represents {d e : Diagram} {w : ℤ} {v : Poly}
    (h : ∀ n, normalized d e w n = coeff (substitute v) n) :
    Represents d.raw e.raw w v :=
  fun n => (normalized_coeff d e w n).symm.trans (h n)

theorem nontrivial_gap (d e : Diagram) (w : ℤ) (v : Poly)
    (h : ∀ n, normalized d e w n = coeff (substitute v) n)
    (u : V.UnitVal (value v)) (k : ¬ Three.Unknotted (d.close e)) :
    48 ≤ curvature v :=
  le_of_not_gt fun c => k (transport (Three.below_48 (represents h) u c))

end Jones.Arborescent.Pillow.Geometry.Diagram
