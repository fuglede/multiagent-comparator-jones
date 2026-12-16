import ArborescentTopology.DoubleDisk

/-!
# The boundary of a product of two disks as a three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three
namespace ProductSphere

def shape : Measure where
  length x := max (SumBall.norm x.1.1) (SumBall.norm (x.1.2,x.2))
  continuous := by unfold SumBall.norm;fun_prop
  zero := by norm_num [SumBall.norm]
  positive x h := by
    by_contra! e
    obtain ⟨a,b⟩ := max_le_iff.mp e
    have d := SumBall.norm_zero (le_antisymm b (SumBall.norm_nonneg _))
    exact h (Prod.ext (Prod.ext (SumBall.norm_zero (le_antisymm a
      (SumBall.norm_nonneg _))) (Prod.mk.inj d).1) (Prod.mk.inj d).2)
  mul t ht x := by
    simp only [dilate,Ball.times,SumBall.norm,abs_mul,abs_of_nonneg ht,mul_max_of_nonneg _ _ ht]
    congr 1 <;> ring

abbrev Surface := shape.Level

def toRound : Surface ≃ₜ RoundThree :=
  shape.transport euclidean (.refl _) (by intro t _ x; rfl)

instance : CompactSpace Surface := (Three.round.trans toRound.symm).compactSpace

def first (p : Surface) : Diamond :=
  ⟨p.val.1.1,by
    have e : SumBall.norm p.val.1.1 ≤ 1 :=
      (le_max_left (SumBall.norm p.val.1.1) (SumBall.norm (p.val.1.2,p.val.2))).trans p.prop.le
    unfold SumBall.norm at e;linarith⟩

def second (p : Surface) : Diamond :=
  ⟨(p.val.1.2,p.val.2),by
    have e : SumBall.norm (p.val.1.2,p.val.2) ≤ 1 :=
      (le_max_right (SumBall.norm p.val.1.1) (SumBall.norm (p.val.1.2,p.val.2))).trans p.prop.le
    unfold SumBall.norm at e;linarith⟩

theorem on_edge (p : Surface) :
    max (SumBall.norm (first p).val) (SumBall.norm (second p).val) = 1 := p.prop

def pack (d e : Diamond) (t : max (SumBall.norm d.val) (SumBall.norm e.val) = 1) : Surface :=
  ⟨((d.val,e.val.1),e.val.2),t⟩

theorem equal {p q : Surface} :
    p=q ↔ first p = first q ∧ second p = second q := by
  constructor
  · intro e;rw [e];exact ⟨rfl,rfl⟩
  rintro ⟨a,b⟩
  obtain ⟨c,d⟩ := Prod.mk.inj (congrArg Subtype.val b)
  exact Subtype.ext (Prod.ext (Prod.ext (congrArg Subtype.val a) c) d)

theorem second_continuous : Continuous second := by unfold second;fun_prop

theorem equator (p : Surface) : toRound p ∈ Equator ↔ (second p).val = (0,0) := by
  have a := (inv_pos.mpr (euclidean.positive p.val (Measure.nonzero p))).ne'
  change ((euclidean.length p.val)⁻¹ * p.val.1.2 = 0 ∧
    (euclidean.length p.val)⁻¹ * p.val.2 = 0) ↔ _
  simp [a,second,mul_eq_zero]

theorem opposite_norm (d : Diamond) :
    SumBall.norm (oppositeDisk d).val = SumBall.norm d.val := by simp [SumBall.norm,oppositeDisk]

def invol (p : Surface) : Surface :=
  pack (first p) (oppositeDisk (second p)) (by rw [opposite_norm,on_edge])

def project (p : Surface) : Surface :=
  pack (first p) (doubleDisk (second p)) (by rw [double_norm,on_edge])

theorem project_continuous : Continuous project := by
  have t := double_continuous.comp second_continuous
  unfold project pack first
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.fst.fst).prodMk t.subtype_val.fst).prodMk t.subtype_val.snd

theorem project_onto : Function.Surjective project := by
  intro p
  obtain ⟨d,a⟩ := double_onto (second p)
  refine ⟨pack (first p) d (by rw [← double_norm d,a,on_edge]),equal.mpr ⟨rfl,a⟩⟩

theorem project_orbit (x y : Surface) : project x = project y ↔ x=y ∨ x=invol y := by
  rw [equal,equal (p:=x) (q:=y),equal]
  change first x = first y ∧ doubleDisk (second x) = doubleDisk (second y) ↔
    _ ∨ first x = first y ∧ second x = oppositeDisk (second y)
  rw [double_eq,and_or_left]

theorem fixed_iff (p : Surface) : invol p = p ↔ (second p).val = (0,0) := by
  rw [equal]
  have v : first (invol p) = first p := rfl
  rw [and_iff_right v,Subtype.ext_iff]
  change -(second p).val = (second p).val ↔ _
  simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem cover : BranchMap (toRound ∘ project) invol Equator := by
  have t := toRound.continuous.comp project_continuous
  refine ⟨t.isClosedMap.isQuotientMap t (toRound.surjective.comp project_onto),?_,?_,?_,?_⟩
  · unfold invol pack first second oppositeDisk
    fun_prop
  · intro p
    exact equal.mpr ⟨rfl,Subtype.ext (neg_neg _)⟩
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,toRound.injective.eq_iff,project_orbit]
  intro p
  rw [Function.comp_apply,equator,fixed_iff]
  have t (d : Diamond) : d.val = (0,0) ↔ SumBall.norm d.val = 0 :=
    ⟨fun h => by simp [h,SumBall.norm],SumBall.norm_zero⟩
  rw [t,t]
  exact (double_norm _).congr_left

end ProductSphere

end Jones.Arborescent.Pillow.Geometry.Comparison
