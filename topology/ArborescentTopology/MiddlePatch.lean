import ArborescentTopology.BoxSides

/-!
# Local comparison with both pole trivializations at a hidden point
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Holonomy
open Periods (pull Cochain Route)

variable {K : Set RoundThree} {n : ℕ}

namespace Vertical

variable {G : Type} [Group G] {c : Cochain RoundThree G}
variable {P : Projection K n}

open Winding LocalCrossing Patch
variable {x y : K} {F : Frame P x y} {r t d : ℝ} {a b : Bool}

variable {z : Space}

structure Window (F : Frame P x y) (t d : ℝ) (c : Cochain RoundThree G) where
  pos : 0 < d
  middle : ∀ z ∈ box d t, Middle F z
  read : RoundThree → G
  prim : ∀ z ∈ box d t, PrimitiveAt c read (boxMap F z)

theorem FlatOff.window (h : FlatOff K c) (F : Frame P x y) (e : Angle ≃ₜ K)
    (l : altitude y.val < t) (u : t < altitude x.val) (v : 0 < r) :
    ∃ d, d < r ∧ Nonempty (Window F t d c) := by
  have a := middle_near F e l u
  have b := a.self_of_nhds
  obtain ⟨f,j⟩ := h _ b.away
  rw [← box_nhds b.valid.2.1,eventually_map] at j
  obtain ⟨d,k,q,m⟩ := box_inside (a.and j) v
  exact ⟨d,q,⟨k,fun _ w => (m w).1,f,fun _ w => (m w).2⟩⟩

def stripe (d t : ℝ) (i b : Bool) : Set Space :=
  (if i then Set.Ioo (-d) d ×ˢ sector d b else sector d b ×ˢ Set.Ioo (-d) d)
    ×ˢ Set.Ioo (t-d) (t+d)

theorem stripe_connected (l : 0 < d) (t i b) : IsConnected (stripe d t i b) := by
  have p := sector_connected l b
  have q := isConnected_Ioo (show -d < d by linarith)
  have w := isConnected_Ioo (show t-d < t+d by linarith)
  cases i
  · exact (p.prod q).prod w
  exact (q.prod p).prod w

theorem stripe_sub (i b : Bool) : stripe d t i b ⊆ box d t := by
  intro u h
  cases i
  · exact ⟨⟨abs_lt.mp (sector_bound (a := b) h.1.1).1,h.1.2⟩,h.2⟩
  exact ⟨⟨h.1.1,abs_lt.mp (sector_bound (a := b) h.1.2).1⟩,h.2⟩

namespace Window

variable (W : Window F t d c) (A : Labels K c)

include W in
theorem exposed (k : z ∈ box d t) (i) :
    boxMap F z ∈ visible K i ↔ ∃ b, z ∈ stripe d t i b := by
  have m := W.middle _ k
  cases i
  · rw [m.bot]
    constructor
    · intro v
      obtain ⟨b,h⟩ := sector_cases (abs_lt.mpr k.1.1) v
      exact ⟨b,⟨h,k.1.2⟩,k.2⟩
    rintro ⟨b,h⟩
    exact (sector_bound (a := b) h.1.1).2
  rw [m.top]
  constructor
  · intro v
    obtain ⟨b,h⟩ := sector_cases (abs_lt.mpr k.1.2) v
    exact ⟨b,⟨k.1.1,h⟩,k.2⟩
  rintro ⟨b,h⟩
  exact (sector_bound (a := b) h.1.2).2

def ratio (i b : Bool) : G :=
  let v := boxMap F (stripe_connected W.pos t i b).nonempty.choose
  (W.read v)⁻¹ * A.read i v

theorem compare_stripe (i b) (h : z ∈ stripe d t i b) :
    (W.read (boxMap F z))⁻¹ * A.read i (boxMap F z) = W.ratio A i b := by
  let k := stripe_connected W.pos t i b
  refine compare k.isPreconnected ?_ (fun _ m => W.prim _ (stripe_sub i b m))
    (fun p m => A.prim i _ ((W.exposed (stripe_sub i b m) i).mpr ⟨b,m⟩)) h k.nonempty.choose_spec
  exact fun p m => (show ContinuousAt (boxMap F) p from
    (box_nhds (W.middle _ (stripe_sub i b m)).valid.2.1).le).continuousWithinAt

end Window

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
