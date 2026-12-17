import ArborescentTopology.OpenPeriods

/-!
# Realizing the cutting sphere as two meridional disks along their rim
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Graph SumBall

def disks : Ports Angle Diamond Diamond :=
  let e := (rim_continuous.isClosedEmbedding rim_injective).isEmbedding
  ⟨rim,rim,e,e⟩

theorem diagonal_max (x y : ℝ) :
    max |x / 2 + y| |x / 2 - y| = SumBall.norm (x,y) := by
  simp only [SumBall.norm]
  rcases le_total 0 x with a|a <;> rcases le_total 0 y with b|b
  · rw [abs_of_nonneg a,abs_of_nonneg b,abs_of_nonneg (by linarith : 0 ≤ x/2+y),
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · rw [abs_of_nonneg a,abs_of_nonpos b,abs_of_nonneg (by linarith : 0 ≤ x/2-y),
      max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  · rw [abs_of_nonpos a,abs_of_nonneg b,abs_of_nonpos (by linarith : x/2-y ≤ 0),
      max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  rw [abs_of_nonpos a,abs_of_nonpos b,abs_of_nonpos (by linarith : x/2+y ≤ 0),
    max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
  ring

def dome (b : Bool) (x : Diamond) : Pyramid :=
  ⟨((x.val.1/2+x.val.2,x.val.1/2-x.val.2),sign b * (1-SumBall.norm x.val)),by
    simp only [gauge,diagonal_max,abs_mul,abs_of_nonneg (sub_nonneg.mpr (norm_bounds x).2)]
    cases b <;> norm_num [sign]⟩

theorem dome_equal {i j : Bool} {x y : Diamond} (h : dome i x = dome j y) : x = y := by
  have t := congrArg (fun u : Pyramid => u.val.1) h
  simp only [dome,Prod.mk.injEq] at t
  exact Subtype.ext (Prod.ext (by linarith [t.1,t.2]) (by linarith [t.1,t.2]))

theorem dome_embed (i : Bool) : IsEmbedding (dome i) := by
  have c : Continuous (dome i) := by unfold dome SumBall.norm;fun_prop
  exact (c.isClosedEmbedding (fun _ _ h => dome_equal h)).isEmbedding

theorem dome_joint : Joint disks.l disks.r (dome false) (dome true) := by
  refine ⟨dome_embed _,dome_embed _,?_⟩
  intro x y
  constructor
  · intro h
    obtain rfl := dome_equal h
    have t := congrArg (fun u : Pyramid => u.val.2) h
    simp only [dome,sign,Bool.false_eq_true,ite_true,ite_false] at t
    obtain ⟨a,e⟩ := (rim_boundary x).mp (by linarith)
    exact ⟨a,e.symm,e.symm⟩
  rintro ⟨a,rfl,rfl⟩
  have v := (rim_boundary (rim a)).mpr ⟨a,rfl⟩
  exact Subtype.ext (by simp [dome,disks,v])

theorem dome_spans : Spans (dome false) (dome true) := by
  rintro ⟨⟨⟨x,y⟩,z⟩,p⟩
  change max |x| |y| + |z| = 1 at p
  have t : SumBall.norm (x+y,(x-y)/2) = max |x| |y| := by
    rw [← diagonal_max,show (x+y)/2+(x-y)/2=x by ring,show (x+y)/2-(x-y)/2=y by ring]
  let d : Diamond := ⟨(x+y,(x-y)/2),by
    simp only [SumBall.norm] at t
    linarith [abs_nonneg z]⟩
  rcases le_total z 0 with a|a
  · rw [abs_of_nonpos a] at p
    exact .inl ⟨d,Subtype.ext (by simp [dome,d,sign,t];constructor <;> (try constructor) <;> linarith)⟩
  rw [abs_of_nonneg a] at p
  exact .inr ⟨d,Subtype.ext (by simp [dome,d,sign,t];constructor <;> (try constructor) <;> linarith)⟩

theorem disk_model : ∃ e : disks.Space ≃ₜ Pyramid,
    (∀ x, e (disks.left x) = dome false x) ∧ (∀ x, e (disks.right x) = dome true x) :=
  (ports disks).equivalence dome_joint disks.sides dome_spans

end Jones.Arborescent.Pillow.Geometry.Comparison
