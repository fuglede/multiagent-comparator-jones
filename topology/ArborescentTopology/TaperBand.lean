import ArborescentTopology.SplitFibre

/-!
# Making space in a torus collar for a half-disk over each fibre
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Graph (Spans base)
def weight (b : Bool) (z : Bool × Tube) := if b = z.1 then height z.2 else 0

def extra (b : Bool) : Torus → ℝ := Function.extend belts (weight b) (fun _ => 0)

theorem weight_comp (b : Bool) : extra b ∘ belts = weight b := by
  apply Function.FactorsThrough.extend_comp
  rintro ⟨i,z⟩ ⟨j,w⟩ (h : belt i z = belt j w)
  obtain rfl := belt_inj h
  by_cases k : i = j
  · rw [k]
  rw [show j = !i by cases i <;> cases j <;> simp_all] at h
  have e := (height_zero z).mpr ((belt_end _ _).mp h)
  simp [weight,e]

theorem extra_continuous (b : Bool) : Continuous (extra b) := by
  apply belts_quotient.continuous_iff.mpr
  rw [weight_comp]
  apply continuous_prod_of_discrete_left.mpr
  intro i
  simp only [weight]
  by_cases e : b = i
  · simpa only [e,ite_true] using height_continuous
  simpa only [e,ite_false] using (continuous_const : Continuous (fun _ : Tube => (0:ℝ)))

theorem extra_on (b : Bool) (z : Tube) : extra b (belt b z) = height z :=
  (congrFun (weight_comp b) (b,z)).trans (ite_eq_left rfl)

theorem extra_off (b : Bool) (z : Tube) : extra b (belt (!b) z) = 0 :=
  (congrFun (weight_comp b) (!b,z)).trans (ite_eq_right (by change b ≠ !b; cases b <;> decide))

theorem extra_nonneg (b : Bool) (t : Torus) : 0 ≤ extra b t := by
  obtain ⟨i,z,rfl⟩ := belt_onto t
  by_cases k : i = b
  · rw [k,extra_on]
    exact height_nonneg _
  rw [show i = !b by cases i <;> cases b <;> simp_all,extra_off]

def squeeze (b : Bool) (z : Band) : Band :=
  (⟨z.1.val/(1+extra b z.2),by
    have a := extra_nonneg b z.2
    exact ⟨div_nonneg z.1.prop.1 (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [z.1.prop.2])⟩⟩,z.2)

def annex (b : Bool) (z : Layer) : Band :=
  (⟨(1+depth z)/(1+height z.2),by
    have a := height_nonneg z.2
    exact ⟨div_nonneg (by linarith [(depth_bounds z).1]) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [(depth_bounds z).2])⟩⟩,belt b z.2)

theorem squeeze_embedding (b : Bool) : IsEmbedding (squeeze b) := by
  have k (z : Band) : 1+extra b z.2 ≠ 0 := by linarith [extra_nonneg b z.2]
  have c : Continuous (squeeze b) := by
    exact ((continuous_fst.subtype_val.div (continuous_const.add
      ((extra_continuous b).comp continuous_snd)) k).subtype_mk _).prodMk continuous_snd
  apply (c.isClosedEmbedding _).isEmbedding
  rintro ⟨r,z⟩ ⟨s,w⟩ e
  obtain ⟨u,rfl⟩ := Prod.mk.inj e
  exact Prod.ext (Subtype.ext ((div_left_inj₀ (k (r,z))).mp (congrArg Subtype.val u))) rfl

theorem squeeze_base (b : Bool) (t : Torus) : squeeze b (base t) = base t :=
  Prod.ext (Subtype.ext (zero_div _)) rfl

theorem squeeze_other (b : Bool) (v : Tube) :
    squeeze b (atWall (belt (!b) v)) = atWall (belt (!b) v) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change 1/(1+extra b (belt (!b) v)) = (1:ℝ)
  rw [extra_off,add_zero,div_one]

theorem annex_continuous (b : Bool) : Continuous (annex b) := by
  have c : Continuous depth := continuous_fst.subtype_val.mul
    (height_continuous.comp continuous_snd)
  exact (((continuous_const.add c).div (continuous_const.add
    (height_continuous.comp continuous_snd))
    (fun z => by change 1 + height z.2 ≠ 0;linarith [height_nonneg z.2])).subtype_mk _).prodMk
    ((belt_embedding b).continuous.comp continuous_snd)

theorem annex_top (b : Bool) (v : Tube) : annex b (1,v) = atWall (belt b v) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (1+1*height v)/(1+height v) = (1:ℝ)
  rw [one_mul,div_self (by linarith [height_nonneg v])]

theorem annex_eq {b : Bool} {z w : Layer} :
    annex b z = annex b w ↔ z.2 = w.2 ∧ depth z = depth w := by
  simp only [annex,Prod.mk.injEq,Subtype.ext_iff,(belt_embedding b).injective.eq_iff]
  have t : 1 + height z.2 ≠ 0 := by linarith [height_nonneg z.2]
  constructor
  · rintro ⟨a,e⟩
    rw [← e,div_left_inj₀ t] at a
    exact ⟨e,add_left_cancel a⟩
  rintro ⟨a,e⟩
  rw [a,e]
  exact ⟨rfl,rfl⟩

theorem squeeze_meets {b : Bool} {x : Band} {z : Layer} :
    squeeze b x = annex b z ↔ x = atWall (belt b z.2) ∧ depth z = 0 := by
  constructor
  · intro j
    obtain ⟨a,t⟩ := Prod.mk.inj j
    have u : x.1.val/(1+extra b x.2) = (1+depth z)/(1+height z.2) :=
      congrArg Subtype.val a
    rw [t,extra_on,div_left_inj₀ (by linarith [height_nonneg z.2])] at u
    have l := (depth_bounds z).1
    exact ⟨Prod.ext (Subtype.ext (show x.1.val = 1 by linarith [x.1.prop.2])) t,
      by linarith [x.1.prop.2]⟩
  rintro ⟨rfl,h⟩
  refine Prod.ext (Subtype.ext ?_) rfl
  change 1/(1+extra b (belt b z.2)) = (1+depth z)/(1+height z.2)
  rw [extra_on,h,add_zero]

theorem squeeze_span (b : Bool) : Spans (squeeze b) (annex b) := by
  rintro ⟨r,t⟩
  have p := extra_nonneg b t
  have w : 0 < 1 + extra b t := by linarith
  rcases le_or_gt (r.val*(1+extra b t)) 1 with h|h
  · let s : I := ⟨_,mul_nonneg r.prop.1 w.le,h⟩
    exact .inl ⟨(s,t),Prod.ext (Subtype.ext (mul_div_cancel_right₀ _ w.ne')) rfl⟩
  obtain ⟨c,v,rfl⟩ := belt_onto t
  have q : c = b := by
    by_contra e
    rw [show c = !b by cases b <;> cases c <;> simp_all,extra_off] at h
    linarith [r.prop.2]
  subst c
  rw [extra_on] at h w
  have j := mul_le_of_le_one_left w.le r.prop.2
  have t : 0 < height v := by
    by_contra! e
    linarith
  let s : I := ⟨(r.val*(1+height v)-1)/height v,
    div_nonneg (by linarith) t.le,(div_le_one t).mpr (by linarith)⟩
  refine .inr ⟨(s,v),Prod.ext (Subtype.ext ?_) rfl⟩
  change (1+(r.val*(1+height v)-1)/height v * height v)/(1+height v) = r.val
  rw [div_mul_cancel₀ _ t.ne',div_eq_iff w.ne']
  ring

end Jones.Arborescent.Pillow.Geometry.Direct
