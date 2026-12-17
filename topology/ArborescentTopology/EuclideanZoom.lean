import ArborescentTopology.TwoFibres

/-!
# Open embeddings of Euclidean space fixed near a point with small image
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

theorem line_open {f : ℝ → ℝ} (c : Continuous f) (s : StrictMono f) : IsOpenEmbedding f := by
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨c,s.injective,?_⟩
  intro U o
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,h,rfl⟩
  obtain ⟨l,r,⟨a,b⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds h)
  exact mem_of_superset (Ioo_mem_nhds (s a) (s b))
    ((intermediate_value_Ioo (a.trans b).le c.continuousOn).trans (Set.image_mono k))

def denom (r t : ℝ) := r + max r |t|

theorem denom_pos {r : ℝ} (a : 0 < r) (t : ℝ) : 0 < denom r t :=
  add_pos a (lt_max_of_lt_left a)

theorem denom_mono {r x y : ℝ} (a : 0 < r) (h : x < y) : x / denom r x < y / denom r y := by
  rw [div_lt_div_iff₀ (denom_pos a _) (denom_pos a _)]
  by_cases s : x < 0 ∧ 0 < y
  · exact (mul_neg_of_neg_of_pos s.1 (denom_pos a _)).trans (mul_pos s.2 (denom_pos a _))
  have p := mul_lt_mul_of_pos_right h a
  rcases le_or_gt 0 x with m|m
  · rw [denom,denom,abs_of_nonneg m,abs_of_nonneg (m.trans h.le)]
    by_cases v : y ≤ r
    · rw [max_eq_left v,max_eq_left (h.le.trans v)]
      linarith
    rw [max_eq_right (not_le.mp v).le]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_right r x) (m.trans h.le)]
  have k : y ≤ 0 := by by_contra! e;exact s ⟨m,e⟩
  rw [denom,denom,abs_of_nonpos k,abs_of_nonpos m.le]
  by_cases v : -x ≤ r
  · rw [max_eq_left v,max_eq_left (by linarith : -y ≤ r)]
    linarith
  rw [max_eq_right (not_le.mp v).le]
  nlinarith [mul_le_mul_of_nonpos_left (le_max_right r (-y)) m.le]

theorem line_zooms : Zooms ℝ := by
  intro x U o b
  obtain ⟨e,a,t⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds b)
  have p := half_pos a
  let f (y : ℝ) := x + e * ((y-x) / denom (e/2) (y-x))
  refine ⟨f,line_open ?_ ?_,?_,Metric.ball x (e/2),Metric.isOpen_ball,Metric.mem_ball_self p,?_⟩
  · have c : Continuous (denom (e/2)) := by unfold denom;fun_prop
    unfold f
    fun_prop (disch := exact fun _ => (denom_pos p _).ne')
  · intro l r k
    exact add_lt_add_right (mul_lt_mul_of_pos_left (denom_mono p (sub_lt_sub_right k x)) a) x
  · intro y
    apply t
    rw [Metric.mem_ball,Real.dist_eq]
    dsimp [f]
    rw [add_sub_cancel_left,abs_mul,abs_of_pos a,abs_div,abs_of_pos (denom_pos p _)]
    exact mul_lt_of_lt_one_right a ((div_lt_one (denom_pos p _)).mpr
      (lt_add_of_pos_of_le p (le_max_right ..)))
  intro y m
  rw [Metric.mem_ball,Real.dist_eq] at m
  dsimp [f,denom]
  rw [max_eq_left m.le,add_halves,mul_div_cancel₀ _ a.ne']
  ring

theorem product_zooms {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : Zooms X) (q : Zooms Y) : Zooms (X × Y) := by
  rintro ⟨x,y⟩ U o b
  obtain ⟨V,W,v,w,m,n,t⟩ := isOpen_prod_iff.mp o x y b
  obtain ⟨f,k,s,A,a,i,d⟩ := p x V v m
  obtain ⟨g,l,h,B,c,j,e⟩ := q y W w n
  exact ⟨Prod.map f g,k.prodMap l,fun z => t ⟨s z.1,h z.2⟩,A ×ˢ B,a.prod c,⟨i,j⟩,
    fun z b => Prod.ext (d _ b.1) (e _ b.2)⟩

theorem space_zooms : Zooms Space :=
  product_zooms (product_zooms line_zooms line_zooms) line_zooms

end Jones.Arborescent.Pillow.Geometry.Brown
