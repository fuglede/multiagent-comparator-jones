import ArborescentTopology.Oriented

/-!
# The crossing sign from the two projected chords and their heights
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

open unitInterval Patch

namespace Flow

def nearIn : I := ⟨3/8, by constructor <;> norm_num⟩
def nearOut : I := ⟨5/8, by constructor <;> norm_num⟩

/-- Both sample points lie in the open interval where the projected
arcs are straight. The direction is that of the oriented strand. -/
def chord (inv b incoming : Bool) : Plane :=
  let v := diagram (arc inv b nearOut) - diagram (arc inv b nearIn)
  if incoming then v else -v

def height (inv b : Bool) := (arc inv b half).1.2

def det2 (a b : Plane) := a.1*b.2 - a.2*b.1

def orientedArea (inv : Bool) (f : Flow) :=
  let v := chord inv false f.1.1
  let w := chord inv true f.1.2
  if height inv false > height inv true then det2 v w else det2 w v

theorem overstrand (inv : Bool) : height inv inv > height inv (!inv) := by
  obtain ⟨l,r⟩ := linear_crossing inv half (by norm_num [half]) (by norm_num [half])
  cases inv <;> norm_num [height, l, r, Disk.side]

theorem signed_area (inv : Bool) (f : Flow) :
    orientedArea inv f = (crossingSign inv f : ℝ) / 6 := by
  obtain ⟨a,b⟩ := linear_crossing inv nearIn (by norm_num [nearIn]) (by norm_num [nearIn])
  obtain ⟨c,d⟩ := linear_crossing inv nearOut (by norm_num [nearOut]) (by norm_num [nearOut])
  obtain ⟨l,r⟩ := linear_crossing inv half (by norm_num [half]) (by norm_num [half])
  rcases f with ⟨⟨u,v⟩, _⟩
  cases inv <;> cases u <;> cases v <;>
    simp only [orientedArea, height, det2, chord, crossingSign, a, b, c, d, l, r] <;>
    norm_num [diagram, Disk.side, nearIn, nearOut]

theorem sign_rule (inv : Bool) (f : Flow) :
    orientedArea inv f ≠ 0 ∧ crossingSign inv f = if 0 < orientedArea inv f then 1 else -1 := by
  rw [signed_area]
  unfold crossingSign
  split <;> norm_num

end Flow

theorem track_start (inv b) : track inv b 0 = endpoint b := by
  cases inv <;> simp [track, Disk.side, rotate_zero]

theorem track_end (inv b) : track inv b 1 = endpoint (!b) := by
  have a (i) : rotate 1 (endpoint i) = endpoint (!i) := by
    apply chart.injective
    apply Subtype.ext
    rw [rotate_one, endpoint_mark, endpoint_mark, (shear_marks i).2]
  cases inv
  · simpa [track, Disk.side] using a b
  · have e := congrArg (rotate (-1)) (a (!b))
    simpa [track, Disk.side, rotate_add, rotate_zero] using e.symm

end Jones.Arborescent.Pillow.Geometry.Diagram
