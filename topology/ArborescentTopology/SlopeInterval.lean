import ArborescentTopology.SlopeCrossings

/-!
# Choosing a straight diagonal interval strictly after the last crossing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

open Bracket.Model.Ribbon

namespace Collar

variable {x y : ℝ} {F : Angle × ℝ → Plane} {g : Angle → ℝ}

open Twists Screen.Bracket

variable {A : Frame} {n : ℕ} {u : Visit n → ℝ} {t : Fin n → Bool}
    {w : Space} {a d : ℝ}

open scoped NNReal

variable {f L : Angle → ℝ} {z : Angle} {δ : ℝ} {K : ℝ≥0} {c : Angle → Plane}

def Run (c : Angle → Plane) (g : Angle → ℝ) (w : Space) (x : ℝ) :=
  ∀ᶠ s in 𝓝 x, arc c g (phase s) = ((w.1.1+s,w.1.2+s),w.2)

theorem Run.chart (p : Run c g w x) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝 x, ∀ v : Plane,
      stack (ribbon δ c) g (phase s,v) = Twists.diagonal w s v := by
  have a : ∀ᶠ s in 𝓝 x, (Prod.fst ∘ c) (phase s) = w.1.1+s :=
    p.mono fun _ i => congrArg (Prod.fst ∘ Prod.fst) i
  have b : ∀ᶠ s in 𝓝 x, (Prod.snd ∘ c) (phase s) = w.1.2+s :=
    p.mono fun _ i => congrArg (Prod.snd ∘ Prod.fst) i
  filter_upwards [affine_weight a,affine_weight b] with δ k j
  filter_upwards [p,k,j] with s i o r v
  obtain ⟨m,n⟩ := Prod.mk.inj i
  simp [stack,ribbon,heading,m,n,o,r,Twists.diagonal,sub_eq_add_neg]

theorem Run.after (p : Run c g w x) (q : x ∈ Ioo (0:ℝ) 2)
    (b : ∀ i, u i ∈ Ioo (0:ℝ) x) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ a d, 0 ≤ a ∧ a < d ∧ d ≤ (2:ℝ) ∧
      (∀ i, u i ∈ Ioo 0 a) ∧ ∀ s ∈ Ioo a d, ∀ v : Plane,
      stack (ribbon δ c) g (phase s,v) = Twists.diagonal w s v := by
  have l : ∀ᶠ y in 𝓝 x, ∀ i, u i < y := eventually_all.mpr fun i => lt_mem_nhds (b i).2
  filter_upwards [p.chart] with δ h
  obtain ⟨a,d,m,t⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (h.and (l.and (isOpen_Ioo.eventually_mem q)))
  obtain ⟨a',v,k⟩ := exists_between m.1
  obtain ⟨d',j,y⟩ := exists_between m.2
  have A := t (show a' ∈ Ioo a d from ⟨v,k.trans m.2⟩)
  have D := t (show d' ∈ Ioo a d from ⟨m.1.trans j,y⟩)
  exact ⟨a',d',A.2.2.1.le,k.trans j,D.2.2.2.le,fun i => ⟨(b i).1,A.2.1 i⟩,
    fun _ e => (t (Ioo_subset_Ioo v.le y.le e)).1⟩

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
