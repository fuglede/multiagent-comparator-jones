import ArborescentTopology.States

/-!
# Expanding the two open channels over all choices of smoothings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

/-- Multiplication by (-A²-A⁻²)^m against a coefficient test. -/
def circles : ℕ → Test → Test
  | 0, f => f
  | m + 1, f => fun n => -circles m f (n+2) - circles m f (n-2)

theorem circles_step (m : ℕ) (f : Test) :
    circles (m+1) f = act Laurent.loop (circles m f) :=
  funext fun n => (loop_act _ n).symm

theorem circles_add (m k : ℕ) (f : Test) :
    circles (m+k) f = circles m (circles k f) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m i => rw [Nat.succ_add, circles_step, i, circles_step]

theorem circles_ways (m : ℕ) (p : Pairing) (f g : Test) :
    circles m (ways p f g) = ways p (circles m f) (circles m g) := by
  induction m with
  | zero => rfl
  | succ m i =>
    rw [circles_step, i, circles_step, circles_step]
    funext n
    unfold ways
    rw [distribute, interchange Laurent.loop p.1, interchange Laurent.loop p.2]

def pick (f g : Test) (b : Bool) : Test := if b then g else f

theorem sum_channels (f g : Test) (p : Pairing) (i : Bool) (m : ℕ) :
    circles m (pick (ways p f g) (ways p g (act Laurent.loop g)) i) =
    ways p (circles m (pick f g i)) (circles m (pick g (circles 1 g) i)) := by
  cases i
  · exact circles_ways m p f g
  · rw [circles_step]
    exact circles_ways m p _ _

theorem sum_loops (f g : Test) (i j : Bool) (m k : ℕ) :
    circles k (pick (circles m (pick f g i)) (circles m (pick g (circles 1 g) i)) j) =
    circles (m+k+Resolution.loop i j) (pick f g (i || j)) := by
  rw [Nat.add_comm m k, Nat.add_assoc, circles_add, circles_add]
  cases i <;> cases j <;> rfl

theorem open_expansion (d : Diagram) (f g : Test) (n : ℤ) :
    ways (bracket d.raw) f g n =
      ∑ s : d.State, circles (d.internal s) (pick f g (d.matching s)) (n+d.power s) := by
  induction d generalizing f g n with
  | horizontal =>
    change _ = ∑ _s : Unit, f (n+0)
    simp [raw, ways, bracket, act_cons, act_nil]
  | vertical =>
    change _ = ∑ _s : Unit, g (n+0)
    simp [raw, ways, bracket, act_cons, act_nil]
  | tile inv =>
    change _ = ∑ s : Bool, pick f g s (n + if inv == s then -1 else 1)
    rw [Fintype.sum_bool]
    cases inv <;>
      simp [raw, step, ways, bracket, Laurent.compose, positive, negative, prod_act, add_act,
        act_cons, act_nil, loop_act, pick] <;> exact Int.add_comm _ _
  | translate k d i => exact i f g n
  | turn d i =>
    have e : ways (bracket d.raw.turn) f g n = ways (bracket d.raw) g f n := Int.add_comm _ _
    rw [raw, e, i]
    apply Finset.sum_congr rfl
    intro s _
    have h (b) : pick g f b = pick f g (!b) := by cases b <;> rfl
    rw [h]
    rfl
  | sum d e i j =>
    rw [raw, bracket, sum_act, i]
    change _ = ∑ z : d.State × e.State,
      circles (d.internal z.1 + e.internal z.2 + Resolution.loop (d.matching z.1) (e.matching z.2))
        (pick f g (d.matching z.1 || e.matching z.2)) (n + (d.power z.1 + e.power z.2))
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    rw [sum_channels, j]
    apply Finset.sum_congr rfl
    intro t _
    rw [sum_loops, Int.add_assoc]

end Jones.Arborescent.Pillow.Geometry.Diagram
