import ArborescentTopology.WingOrderTable

/-!
# Reading both families of strands against the two axes
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Wing

theorem clock_order_table (i) {x : ℝ} (h : x ∈ Domain) :
    Table i (1/19) (1/9) (clock i x) (offset i x) (height i x) := by
  have cmp (r : ℝ) (j : r ∈ Domain) :
      (clock i x < clock i r ↔ x < r) ∧ (clock i r < clock i x ↔ r < x) ∧
        (clock i x = clock i r ↔ x = r) :=
    ⟨(clock_order i).lt_iff_lt h j,(clock_order i).lt_iff_lt j h,
     ⟨(clock_order i).injOn h j,by rintro rfl;rfl⟩⟩
  have u := cmp 0 (by norm_num [Domain])
  have v := cmp (1/10) (by norm_num [Domain])
  have w := cmp (-(1/10)) (by norm_num [Domain])
  have d := cmp (1/5) (by norm_num [Domain])
  have e := cmp (-(1/5)) (by norm_num [Domain])
  have z : clock i 0 = 0 := by simp [clock]
  have p : clock i (1/10) = 1/19 ∧ clock i (-(1/10)) = -(1/19) := by
    cases i <;> norm_num [clock,denom,offset,wave]
  rw [z] at u
  rw [p.1] at v
  rw [p.2] at w
  have b (a : i = true) : clock i (1/5) = 1/9 ∧ clock i (-(1/5)) = -(1/9) := by
    rw [a]
    norm_num [clock,denom,offset,wave]
  have k := base_table i x
  constructor
  · intro l
    apply k.pos
    cases i <;> simp only [ahead,ite_true,ite_false,Bool.false_eq_true] at l ⊢
    · grind
    rw [(b rfl).1] at d
    rw [(b rfl).2] at e
    grind
  · intro l
    apply k.neg
    cases i <;> simp only [ahead,ite_true,ite_false,Bool.false_eq_true] at l ⊢
    · grind
    rw [(b rfl).1] at d
    rw [(b rfl).2] at e
    grind
  · intro l
    apply k.over
    cases i <;> simp only [upper,ite_true,ite_false,Bool.false_eq_true] at l ⊢
    · grind
    rw [(b rfl).1] at d
    rw [(b rfl).2] at e
    grind
  intro l
  apply k.under
  cases i <;> simp only [lower,ite_true,ite_false,Bool.false_eq_true] at l ⊢ <;> grind

def Matches (f : I → Bool → Plane) (i : Bool) (a b : ℝ) :=
  ∀ t, Table i a b (axisTime t) ((f t true).1 - (f t false).1) ((f t true).2 - (f t false).2)

theorem track_table (i) : Matches (track i) i (1/19) (1/9) := by
  intro t
  have m (j) := (clock_order_table i (index_mem i j t)).div (denom_pos i (index_mem i j t))
  have p := m true
  have q := m false
  rw [index_eq,position] at p q
  cases i <;> simp only [track,axisTime,sign,ite_true,ite_false,Bool.false_eq_true,one_mul,
    neg_mul,neg_neg,neg_div,sub_eq_add_neg] at p q ⊢
  · have u := p.turn
    rw [neg_neg] at u
    exact u.add q
  have u := q.turn
  rw [neg_neg] at u
  exact p.add u

def pair (i : Bool) (t : I) := pass i ((t:ℝ)-1/2)

theorem pair_table (i) : Matches (pair i) i (1/5) (2/5) := by
  intro t
  let x := t.val - 1/2
  have k := base_table i x
  have d := k.add k
  have a : (pair i t true).1 - (pair i t false).1 = offset i x + offset i x := by
    simp [pair,pass,sign,x]
  have b : (pair i t true).2 - (pair i t false).2 = height i x + height i x := by
    simp [pair,pass,sign,x]
  rw [a,b]
  constructor
  · intro v
    apply d.pos
    cases i <;> simp only [ahead,axisTime,ite_true,ite_false,Bool.false_eq_true,x] at v ⊢ <;> grind
  · intro v
    apply d.neg
    cases i <;> simp only [ahead,axisTime,ite_true,ite_false,Bool.false_eq_true,x] at v ⊢ <;> grind
  · intro v
    apply d.over
    cases i <;> simp only [upper,axisTime,ite_true,ite_false,Bool.false_eq_true,x] at v ⊢ <;> grind
  intro v
  apply d.under
  cases i <;> simp only [lower,axisTime,ite_true,ite_false,Bool.false_eq_true,x] at v ⊢ <;> grind

end Wing

end Jones.Arborescent.Pillow.Geometry.Weave
