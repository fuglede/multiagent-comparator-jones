import ArborescentTopology.RectifyCell

/-!
# A shrinking open square in the torus and its closed complement
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Sampling.Cabling
open scoped Classical

namespace Rectify

variable {e h : Torus ≃ₜ Torus} {f g : Torus → Torus} {A B : M}

variable {H K : Plane ≃ₜ Plane} {x y : Plane} {t : I}

def inside (t : I) := Ioo (0:ℝ) (2*t.val) ×ˢ Ioo (0:ℝ) (2*t.val)
def patchAt (t : I) := wrap '' inside t
def fixedPart := {p : I × Torus | p.2 ∉ patchAt p.1}

theorem fixed_closed : IsClosed fixedPart := by
  let S := {p : I × Plane | p.2 ∈ inside p.1}
  have o : IsOpen S := by
    have d : Continuous (fun p : I × Plane => 2*p.1.val) := by fun_prop
    exact ((isOpen_lt (continuous_const (y:=(0:ℝ))) continuous_snd.fst).inter
      (isOpen_lt continuous_snd.fst d)).inter
        ((isOpen_lt (continuous_const (y:=(0:ℝ))) continuous_snd.snd).inter
          (isOpen_lt continuous_snd.snd d))
  have g : fixedPart = (Prod.map (id : I → I) wrap '' S)ᶜ := by
    ext z
    constructor
    · rintro a ⟨⟨t,x⟩,k,rfl⟩
      exact a ⟨_,k,rfl⟩
    rintro a ⟨x,b,c⟩
    exact a ⟨(z.1,x),b,Prod.ext rfl c⟩
  rw [g]
  exact ((IsOpenMap.id.prodMap wrap_quotient.isOpenMap) _ o).isClosed_compl

theorem shrink_mem (h : x ∈ cell) (t : I) : t.val • x ∈ cell := by
  have g {a : ℝ} (k : a ∈ Icc (0:ℝ) 2) : t.val*a ∈ Icc (0:ℝ) 2 :=
    ⟨mul_nonneg t.prop.1 k.1,(mul_le_of_le_one_left k.1 t.prop.2).trans k.2⟩
  exact ⟨g h.1,g h.2⟩

theorem core_eq {u v : ℝ} (h : u ∈ Ioo (0:ℝ) 2) (k : v ∈ Icc (0:ℝ) 2)
    (e : phase u = phase v) : u = v := by
  rcases k.1.eq_or_lt with l|l
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(2:ℝ)) (a:=0)
      ⟨h.1.le,by rw [zero_add];exact h.2⟩
      ⟨k.1,by rw [zero_add,← l];norm_num⟩).mp e
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p:=(2:ℝ)) (a:=0)
    ⟨h.1,by rw [zero_add];exact h.2.le⟩ ⟨l,by rw [zero_add];exact k.2⟩).mp e

theorem inside_eq (h : x ∈ inside t) (k : y ∈ cell) (e : wrap x = wrap y) : x = y := by
  have l : 2*t.val ≤ 2 := mul_le_of_le_one_right zero_le_two t.prop.2
  exact Prod.ext (core_eq ⟨h.1.1,h.1.2.trans_le l⟩ k.1 (congrArg Prod.fst e))
    (core_eq ⟨h.2.1,h.2.2.trans_le l⟩ k.2 (congrArg Prod.snd e))

end Rectify

end Jones.Arborescent.Pillow.Geometry.Screen
