import ArborescentTopology.RoofProfile

/-!
# The middle portion and the two end portions of the double twist
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Roof

def pass (x : ℝ) (j : Bool) : Plane :=
  (-1/2 - sign j*x,sign j*(1/2-|x|))

def active (i j : Bool) (x : ℝ) := slotY i x (pass x j)

def inner (i : Bool) (x : ℝ) := slotX i x (-1,0)

def swept (w : Plane × Plane) :=
  ∃ (i : Bool) (x : ℝ), x ∈ Center ∧
    ((∃ j, (active i j x).see = w) ∨ (inner i x).see = w)

structure Reads (v : Vertex) (q : ℝ) (k : Bool) : Prop where
  valid : Box.roof.valid v
  pos : 0 < Box.roof.size v
  time : Box.roof.time v = (1+q)/2
  pin : Box.roof.pin v = atTime q k
  bound : |q| ≤ 1

variable {i j k : Bool} {x : ℝ}

theorem size_roof {v : Vertex} (h : v.b ≤ 0) : Box.roof.size v = |v.c| - v.b := by
  rw [Box.size,Vertex.old,Box.localX,abs_neg,abs_of_nonpos h]
  ring

theorem reads_active (i j) (a : x ∈ Center) (b : sign k = sign i * sign j) :
    Reads (active i j (sign j*x)) (sign i*time x) k := by
  let v := active i j (sign j*x)
  have w : sign j * (sign j * x) = x := by cases j <;> simp [sign]
  have u : v = ⟨-sign i*(sign j*x),-sign i*(1-|x|),-1/2-x,sign j*(1/2-|x|)⟩ := by
    simp only [v,active,slotY,pass,abs_mul,Wing.signs,one_mul,w]
  have e : v.b ≤ 0 := by rw [u];dsimp only;linarith [a.1]
  have p := abs_le.mpr a
  have g : v.old (Box.roof.localX v) = size x := by
    change Box.roof.size v = _
    rw [size_roof e,u]
    simp only [abs_mul,abs_neg,Wing.signs,abs_of_nonneg (by linarith : 0 ≤ 1-|x|),one_mul]
    unfold size
    ring
  obtain ⟨r,s,h,l⟩ := rate a
  change Reads v _ _
  refine ⟨e,show 0 < v.old (Box.roof.localX v) by rw [g];exact size_pos a,?_,?_,?_⟩
  · rw [Box.time,Vertex.time,g,u,time]
    dsimp only
    ring
  · rw [Box.pin,Vertex.pin,g,Box.localX,u,outside r,b,h,l]
    cases i <;> simp only [sign,ite_true,ite_false,Bool.false_eq_true,Prod.mk.injEq] <;>
      constructor <;> ring
  rw [abs_mul,Wing.signs,one_mul,abs_of_nonneg (by linarith : 0 ≤ time x)]
  exact s

def withinTime (x : ℝ) := x/(1+|x|)

theorem within_bound (a : x ∈ Center) : |withinTime x| ≤ 1/3 := by
  have k : 0 < 1+|x| := by positivity
  rw [withinTime,abs_div,abs_of_pos k,div_le_iff₀ k]
  linarith [abs_le.mpr a]

theorem reads_inner (i) (a : x ∈ Center) (b : sign k = -sign i) :
    Reads (inner i (sign i*x)) (withinTime x) k := by
  let v := inner i (sign i*x)
  have w : -sign i * (sign i * x) = -x := by cases i <;> simp [sign]
  have u : v = ⟨sign i*(1-|x|),-x,-1,0⟩ := by
    simp only [v,inner,slotX,abs_mul,Wing.signs,one_mul,w]
  have e : v.b ≤ 0 := by rw [u];exact neg_nonpos.mpr zero_le_one
  have g : v.old (Box.roof.localX v) = 1+|x| := by
    change Box.roof.size v = _
    rw [size_roof e,u]
    simp [add_comm]
  have r := within_bound a
  have j : 0 < 1+|x| := by positivity
  change Reads v _ _
  refine ⟨e,show 0 < v.old (Box.roof.localX v) by rw [g];exact j,?_,?_,by linarith⟩
  · rw [Box.time,Vertex.time,g,u,withinTime]
    dsimp only
    ring
  rw [Box.pin,Vertex.pin,g,Box.localX,u,center r,b,withinTime,abs_div,abs_of_pos j]
  simp only [neg_neg,zero_div,Prod.mk.injEq,and_true]
  field_simp
  ring

end Roof

end Jones.Arborescent.Pillow.Geometry.Weave
