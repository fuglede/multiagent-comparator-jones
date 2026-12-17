import ArborescentTopology.WingOrder

/-!
# Continuous reparametrization by the original two-strand time
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Wing

theorem clock_ends (i) : clock i (-1) = -1 ∧ clock i (1/2) = 1 := by
  norm_num [clock,denom,offset_outer i (by norm_num : (1:ℝ)/2 ≤ |-1|),
    offset_outer i (by norm_num : (1:ℝ)/2 ≤ |1/2|)]

theorem clock_range (i) {x : ℝ} (h : x ∈ Domain) :
    -1 ≤ clock i x ∧ clock i x ≤ 1 := by
  obtain ⟨l,r⟩ := clock_ends i
  exact ⟨l.ge.trans ((clock_order i).monotoneOn (by norm_num [Domain]) h h.1),
    ((clock_order i).monotoneOn h (by norm_num [Domain]) h.2).trans r.le⟩

abbrev dial (i) := Domain.domRestrict (clock i)

theorem dial_embed (i) : IsEmbedding (dial i) := by
  have j : Continuous (dial i) :=
    continuous_subtype_val.div ((denom_cont i).comp continuous_subtype_val)
      (fun x => (denom_pos i x.prop).ne')
  exact (j.isClosedEmbedding fun x y h =>
    Subtype.ext ((clock_order i).injOn x.prop y.prop h)).isEmbedding

theorem clock_onto (i) {u : ℝ} (h : |u| ≤ 1) : ∃ t, dial i t = u := by
  have c : ContinuousOn (clock i) Domain := continuousOn_id.div (denom_cont i).continuousOn
    (fun _ x => (denom_pos i x).ne')
  have j : u ∈ Set.Icc (clock i (-1)) (clock i (1/2)) := by
    rw [(clock_ends i).1,(clock_ends i).2]
    exact abs_le.mp h
  obtain ⟨x,a,b⟩ := intermediate_value_Icc (by norm_num) c j
  exact ⟨⟨x,a⟩,b⟩

instance : Nonempty Domain := ⟨⟨0,by norm_num [Domain]⟩⟩

def inverse (i) := Function.invFun (dial i)

theorem inverse_eq (i) {u : ℝ} (h : |u| ≤ 1) : clock i (inverse i u) = u :=
  Function.invFun_eq (f := dial i) (clock_onto i h)

theorem inverse_clock (i) {x : ℝ} (h : x ∈ Domain) : (inverse i (clock i x)).val = x :=
  congrArg Subtype.val (Function.leftInverse_invFun (dial_embed i).injective ⟨x,h⟩)

def position (i j : Bool) (t : I) := sign i * sign j * (2*(t:ℝ)-1)

theorem position_range (i j : Bool) (t : I) : |position i j t| ≤ 1 := by
  have a (k) : |sign k| = 1 := by cases k <;> simp [sign]
  rw [position,abs_mul,abs_mul,a,a,one_mul,one_mul]
  exact abs_le.mpr ⟨by linarith [t.prop.1],by linarith [t.prop.2]⟩

def index (i j : Bool) (t : I) := (inverse i (position i j t)).val

theorem index_mem (i j : Bool) (t : I) : index i j t ∈ Domain :=
  (inverse i (position i j t)).prop

theorem index_eq (i j : Bool) (t : I) : clock i (index i j t) = position i j t :=
  inverse_eq i (position_range i j t)

theorem index_cont (i j) : Continuous (index i j) := by
  have t : Continuous (inverse i ∘ position i j) := by
    apply (dial_embed i).continuous_iff.mpr
    rw [show dial i ∘ (inverse i ∘ position i j) = position i j from funext (index_eq i j)]
    unfold position
    fun_prop
  exact t.subtype_val

theorem index_onto (i j) {x} (u : x ∈ Domain) : ∃ t, index i j t = x := by
  obtain ⟨a,b⟩ := clock_range i u
  obtain ⟨t,e⟩ : ∃ t, position i j t = clock i x := by
    refine ⟨⟨(1+sign i*sign j*clock i x)/2,?_⟩,?_⟩
    · cases i <;> cases j <;> simp only [sign,ite_false,ite_true,Bool.false_eq_true] <;>
        constructor <;> linarith
    cases i <;> cases j <;> simp [position,sign] <;> ring
  exact ⟨t,by rw [index,e,inverse_clock i u]⟩

end Wing

end Jones.Arborescent.Pillow.Geometry.Weave
