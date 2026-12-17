import ArborescentTopology.WingClock

/-!
# The two outer balls give full continuous paths through the new pages
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Wing

def track (i : Bool) (t : I) (j : Bool) : Plane :=
  let x := index i j t
  (sign i*offset i x / denom i x, sign j*height i x / denom i x)

theorem moving (i : Bool) : Moving (track i) := by
  intro j
  have a := index_cont i j
  have h := (denom_cont i).comp a
  have k (t) : denom i (index i j t) ≠ 0 := (denom_pos i (index_mem i j t)).ne'
  exact ((continuous_const.mul ((offset_cont i).comp a)).div h k).prodMk
    ((continuous_const.mul ((height_cont i).comp a)).div h k)

def vertex (i j : Bool) (x : ℝ) : Vertex :=
  ⟨sign i*(1-|x|),-sign i*sign j*x,1-|x|+offset i x,sign j*height i x⟩

theorem signs (i : Bool) : |sign i| = 1 := by cases i <;> simp [sign]

variable {x : ℝ}

theorem domain_abs (k : x ∈ Domain) : |x| ≤ 1 :=
  abs_le.mpr ⟨k.1,by linarith [k.2]⟩

theorem vertex_nonneg (i) (k : x ∈ Domain) : 0 ≤ 1-|x|+offset i x := by
  rcases le_total |x| (1/2) with a|a
  · linarith [(abs_le.mp (offset_bound i a)).1]
  rw [offset_outer i a]
  have u := k.1
  have v := k.2
  rw [abs_eq_max_neg,max_def] at *
  split_ifs at * <;> linarith

theorem vertex_valid (i j) (k : x ∈ Domain) : (Box.wing i).valid (vertex i j x) := by
  refine ⟨?_,vertex_nonneg i k⟩
  simp only [vertex,abs_mul,signs,abs_of_nonneg (sub_nonneg.mpr (domain_abs k))]
  cases i <;> simp [sign]

theorem vertex_x (i j x) : (Box.wing i).localX (vertex i j x) = -sign i*offset i x := by
  rw [Box.localX,vertex]
  dsimp only
  ring

theorem vertex_size (i j) (k : x ∈ Domain) : (Box.wing i).size (vertex i j x) = denom i x := by
  rw [Box.size,vertex_x,Vertex.old]
  simp only [vertex,abs_of_nonneg (vertex_nonneg i k),abs_mul,abs_neg,signs,
    abs_of_nonneg (sub_nonneg.mpr (domain_abs k)),one_mul]
  simp only [denom,min_def,abs_eq_max_neg,max_def]
  grind

theorem vertex_pin (i j t) : (Box.wing i).pin (vertex i j (index i j t)) = track i t j := by
  have k := vertex_size i j (index_mem i j t)
  unfold Box.size at k
  rw [Box.pin,Vertex.pin,k,vertex_x]
  simp [vertex,track]

theorem vertex_time (i j t) : (Box.wing i).time (vertex i j (index i j t)) = (t:ℝ) := by
  have k := vertex_size i j (index_mem i j t)
  unfold Box.size at k
  rw [Box.time,Vertex.time,k]
  have v := index_eq i j t
  unfold clock position at v
  simp only [vertex,mul_div_assoc,v]
  cases i <;> cases j <;> simp [sign]

def trace (i : Bool) := {w | ∃ (j : Bool) (x : ℝ), x ∈ Domain ∧ (vertex i j x).see = w}

def picture (i : Bool) := (Subtype.val ∘ source ∘ flank i) '' (tilt '' openBraid (track i))

theorem image (i : Bool) : picture i = trace i := by
  have e (t j) : (source (flank i (bar t (track i t j)))).val =
      (vertex i j (index i j t)).see := by
    have k := index_mem i j t
    rw [← vertex_pin]
    exact Box.source_ray (vertex_valid i j k)
      ((vertex_size i j k).symm ▸ denom_pos i k) (vertex_time i j t).symm
  ext w
  rw [picture,open_range]
  constructor
  · rintro ⟨_,⟨_,⟨t,j,rfl⟩,rfl⟩,rfl⟩
    exact ⟨j,_,index_mem i j t,(e t j).symm⟩
  rintro ⟨j,x,k,rfl⟩
  obtain ⟨t,rfl⟩ := index_onto i j k
  exact ⟨_,⟨_,⟨t,j,rfl⟩,rfl⟩,e t j⟩

end Wing

end Jones.Arborescent.Pillow.Geometry.Weave
