import ArborescentTopology.HandFilling

/-!
# Half-disks in a fibrewise filling and their common annulus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Patch
abbrev Layer := I × Tube

def height (v : Tube) := 1 - |2*(v.1:ℝ)-1|
def depth (z : Layer) := z.1.val * height z.2

theorem height_continuous : Continuous height := by unfold height;fun_prop

theorem height_nonneg (v : Tube) : 0 ≤ height v := by
  apply sub_nonneg.mpr
  rw [abs_le]
  constructor <;> linarith [v.1.prop.1,v.1.prop.2]

theorem height_zero (v : Tube) : height v = 0 ↔ EndPoint v.1 := by
  simp only [height,abs_eq_max_neg,EndPoint,Subtype.ext_iff,
    show ((0:I):ℝ) = 0 from rfl,show ((1:I):ℝ) = 1 from rfl]
  grind

theorem depth_bounds (z : Layer) : 0 ≤ depth z ∧ depth z ≤ height z.2 :=
  ⟨mul_nonneg z.1.prop.1 (height_nonneg _),mul_le_of_le_one_left (height_nonneg _) z.1.prop.2⟩

def sectorPoint (b : Bool) (z : Layer) : Diamond :=
  ⟨(2*(2*z.2.1.val-1),sign b * (height z.2-depth z)),by
    have e : |sign b| = 1 := by cases b <;> simp [sign]
    rw [abs_mul,abs_mul,e,one_mul,abs_of_nonneg (sub_nonneg.mpr (depth_bounds z).2),
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold height
    linarith [(depth_bounds z).1]⟩

def sector (b : Bool) (z : Layer) : Solid := (sectorPoint b z,z.2.2)

theorem sector_continuous (b : Bool) : Continuous (sector b) := by
  unfold sector sectorPoint depth height
  fun_prop

theorem sector_radius (b : Bool) (z : Layer) :
    SumBall.norm (sector b z).1.val = 1 - depth z := by
  have e : |sign b| = 1 := by cases b <;> simp [sign]
  change (|2*(2*z.2.1.val-1)| + 2 * |sign b * (height z.2-depth z)|)/2 = _
  rw [abs_mul,abs_mul,e,one_mul,abs_of_nonneg (sub_nonneg.mpr (depth_bounds z).2),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold height
  ring

theorem sector_start (b : Bool) (v : Tube) : sector b (0,v) = wall (belt b v) := by
  obtain ⟨c,r,a,rfl⟩ := slot_onto v
  rw [belt_slot]
  change (sectorPoint _ _,_) = (rim (theta c b r),_)
  rw [rim_apply]
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  have k : |2*(Branched.bar c r).val-1| = r := by
    have e : |sign c| = 1 := by cases c <;> simp [sign]
    rw [show 2*(Branched.bar c r).val-1 = sign c * r by unfold Branched.bar;dsimp;ring,
      abs_mul,e,one_mul,abs_of_nonneg r.prop.1]
  simp only [sectorPoint,slot,depth,height,k]
  cases c <;> cases b <;> simp [meridian,sign,bit,Branched.bar] <;> ring_nf <;> simp

def middle (v : Tube) := sector false (1,v)

theorem sector_middle (b : Bool) (v : Tube) : sector b (1,v) = middle v := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  simp [middle,sector,sectorPoint,depth]

theorem sector_eq {b c : Bool} {z w : Layer} :
    sector b z = sector c w ↔ z.2 = w.2 ∧ depth z = depth w ∧
      (b = c ∨ depth z = height z.2) := by
  constructor
  · intro j
    have e := congrArg (fun x : Solid => SumBall.norm x.1.val) j
    rw [sector_radius,sector_radius] at e
    have l := sub_right_inj.mp e
    have k := Prod.mk.inj j
    obtain ⟨u,t⟩ := Prod.mk.inj (congrArg Subtype.val k.1)
    change 2*(2*z.2.1.val-1) = 2*(2*w.2.1.val-1) at u
    have v : z.2 = w.2 := Prod.ext (Subtype.ext (by linarith)) k.2
    refine ⟨v,l,?_⟩
    change sign b * (height z.2-depth z) = sign c * (height w.2-depth w) at t
    rw [← l,← v] at t
    cases b <;> cases c <;> simp [sign] at t ⊢ <;> linarith
  rintro ⟨h,k,d⟩
  change (sectorPoint b z,z.2.2) = (sectorPoint c w,w.2.2)
  refine Prod.ext (Subtype.ext ?_) (congrArg (fun x : Tube => x.2) h)
  simp only [sectorPoint,← h,← k]
  rcases d with rfl|e
  · rfl
  simp [e]

theorem sector_wall {b : Bool} {z : Layer} {t : Torus} :
    wall t = sector b z ↔ t = belt b z.2 ∧ depth z = 0 := by
  have u : sector b (0,z.2) = sector b z ↔ depth z = 0 := by
    rw [sector_eq]
    simp [depth,eq_comm]
  constructor
  · intro j
    have e : SumBall.norm (wall t).1.val = 1 := (rim_boundary _).mpr ⟨_,rfl⟩
    rw [j,sector_radius] at e
    have k : depth z = 0 := by linarith
    exact ⟨wall_embedding.injective (j.trans ((u.mpr k).symm.trans (sector_start _ _))),k⟩
  rintro ⟨rfl,h⟩
  exact (sector_start _ _).symm.trans (u.mpr h)

theorem sector_top {b : Bool} {z : Layer} (h : depth z = height z.2) :
    sector b z = middle z.2 := by
  rw [← sector_middle b,sector_eq]
  exact ⟨rfl,by rw [h];simp [depth],.inl rfl⟩

theorem middle_core (a : Angle) : middle (half,a) = core a := by
  refine Prod.ext (Subtype.ext ?_) rfl
  norm_num [middle,sector,sectorPoint,half,depth,central,Periods.core]

theorem sector_span : Graph.Spans (sector false) (sector true) := by
  rintro ⟨d,a⟩
  obtain ⟨c,s,r,rfl⟩ := meridian_onto d
  let v : Tube := (Branched.bar c r,a)
  have k : 2*v.1.val - 1 = sign c * r := by dsimp [v,Branched.bar];ring
  have e : height v = 1-r := by
    have m : |sign c| = 1 := by cases c <;> simp [sign]
    rw [height,k,abs_mul,m,one_mul,abs_of_nonneg r.prop.1]
  let t : I := ⟨1-|2*s.val-1|,by
    constructor
    · exact height_nonneg (s,a)
    linarith [abs_nonneg (2*s.val-1)]⟩
  have m : ∃ b, sign b * |2*s.val-1| = 2*s.val-1 := by
    rcases le_total (2*s.val-1) 0 with j|j
    · exact ⟨false,by rw [abs_of_nonpos j];simp [sign]⟩
    exact ⟨true,by rw [abs_of_nonneg j];simp [sign]⟩
  obtain ⟨b,h⟩ := m
  have y : sector b (t,v) = (meridian c s r,a) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    simp only [sector,sectorPoint,k,depth,e,t,meridian,Prod.mk.injEq]
    constructor
    · ring
    linear_combination (1-r.val) * h
  cases b
  · exact .inl ⟨_,y⟩
  exact .inr ⟨_,y⟩

end Jones.Arborescent.Pillow.Geometry.Direct
