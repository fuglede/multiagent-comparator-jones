import ArborescentTopology.WingRays

/-!
# Matching both active arcs and the returning strand of a pretzel box
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

abbrev Center := Set.Icc (-(1/2):ℝ) (1/2)

theorem label (d : ℝ) (h : |d| = 1) : ∃ i : Bool, sign i = d := by
  rcases eq_or_eq_neg_of_abs_eq (a := d) (b := (1:ℝ)) h with rfl|rfl
  · exact ⟨true,rfl⟩
  exact ⟨false,rfl⟩

def slotX (i : Bool) (x : ℝ) (p : Plane) : Vertex :=
  ⟨sign i*(1-|x|),-sign i*x,p.1,p.2⟩

def slotY (i : Bool) (x : ℝ) (p : Plane) : Vertex :=
  ⟨-sign i*x,-sign i*(1-|x|),p.1,p.2⟩

theorem slot_false (i : Bool) (t : I) (p : Plane) :
    project i false t p = slotX i (t.val-1/2) p := rfl

theorem slot_true (i : Bool) (t : I) (p : Plane) :
    project i true t p = slotY i (t.val-1/2) p := rfl

namespace Wing

def pass (i : Bool) (x : ℝ) (j : Bool) : Plane :=
  (1-|x| + sign j*offset i x, sign j*height i x)

def active (i j : Bool) (x : ℝ) := slotX i x (pass i x j)
def outer (i : Bool) (x : ℝ) := slotY i x (1,0)

def swept (w : Plane × Plane) :=
  ∃ (i : Bool) (x : ℝ), x ∈ Center ∧
    ((∃ j, (active i j x).see = w) ∨ (outer i x).see = w)

theorem signed_offset (i j x) : offset i (sign j*x) = sign j*offset i x := by
  cases j <;> simp [sign,offset_neg]

theorem signed_height (i j x) : height i (sign j*x) = height i x := by
  cases j <;> simp [sign,height_neg]

theorem active_vertex (i j x) : vertex i j (sign j*x) = active i j x := by
  simp only [vertex,active,slotX,pass,signed_offset,signed_height,abs_mul,signs,one_mul,mul_assoc]
  cases j <;> simp [sign]

theorem return_vertex {i j k : Bool} (h : sign k = -sign i*sign j) {x : ℝ}
    (l : -1 ≤ x) (u : x ≤ -(1/2)) :
    vertex i j x = outer k (sign j*(1+x)) := by
  have a : 1/2 ≤ |x| := by rw [abs_of_nonpos (by linarith : x ≤ 0)];linarith
  simp only [vertex,outer,slotY,h,abs_mul,signs,one_mul,abs_of_nonneg (by linarith : 0 ≤ 1+x),
    offset_outer i a,height_outer i a,abs_of_nonpos (by linarith : x ≤ 0),mul_zero,Vertex.mk.injEq]
  cases i <;> cases j <;> simp [sign]

theorem forward (i : Bool) {w} (h : w ∈ trace i) : swept w := by
  obtain ⟨j,x,⟨l,u⟩,rfl⟩ := h
  rcases le_total (-(1/2)) x with e|e
  · have v : |sign j*x| ≤ 1/2 := by rw [abs_mul,signs,one_mul,abs_le];exact ⟨e,u⟩
    refine ⟨i,_,abs_le.mp v,.inl ⟨j,?_⟩⟩
    rw [← active_vertex,show sign j*(sign j*x) = x by cases j <;> simp [sign]]
  obtain ⟨k,d⟩ := label (-sign i*sign j) (by rw [abs_mul,abs_neg,signs,signs,one_mul])
  have v : |sign j*(1+x)| ≤ 1/2 := by rw [abs_mul,signs,one_mul,abs_le];constructor <;> linarith
  exact ⟨k,_,abs_le.mp v,.inr (congrArg Vertex.see (return_vertex d l e).symm)⟩

theorem backward {w} (h : swept w) : ∃ i, w ∈ trace i := by
  obtain ⟨k,x,a,⟨j,rfl⟩|rfl⟩ := h
  · have v : |sign j*x| ≤ 1/2 := by rw [abs_mul,signs,one_mul];exact abs_le.mpr a
    obtain ⟨l,u⟩ := abs_le.mp v
    exact ⟨k,j,_,⟨by linarith,u⟩,congrArg Vertex.see (active_vertex k j x)⟩
  obtain ⟨j,d⟩ := Screen.signed_abs x
  obtain ⟨i,b⟩ := label (-sign k*sign j) (by rw [abs_mul,abs_neg,signs,signs,one_mul])
  have v : sign k = -sign i*sign j := by rw [b];cases j <;> simp [sign]
  have u := abs_le.mpr a
  have e := return_vertex v (x := |x|-1) (by linarith [abs_nonneg x]) (by linarith)
  rw [show 1+(|x|-1) = |x| by ring,d] at e
  exact ⟨i,j,_,⟨by linarith [abs_nonneg x],by linarith⟩,congrArg Vertex.see e⟩

end Wing

end Jones.Arborescent.Pillow.Geometry.Weave
