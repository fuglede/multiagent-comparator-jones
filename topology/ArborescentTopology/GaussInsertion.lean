import ArborescentTopology.GaussRim

/-!
# A consecutive run of complete crossing pairs ties in as a local knot
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable [Fintype α] [Fintype β] {f : α → β} {z : α × Bool → Source} {w : β × Bool → Source}
    {y : α × Bool} {c d : β → Bool}

def punctured (S : Set Bool) (f : α → β) (z : α × Bool → Source)
    (w : β × Bool → Source) (y : α × Bool) (c : β → Bool) :=
  network (Rim (runEdge S w f))
    (.wire (entryName S f z w y) (inr ()) :: exteriorGates S w f c)

theorem punctured_eq (S : Set Bool) (z : α × Bool → Source) (w : β × Bool → Source)
    (y : α × Bool) (h : ∀ i, i ∉ range f → c i = d i) :
    punctured S f z w y c = punctured S f z w y d := by
  rw [punctured,punctured,exterior_eq S w h]

theorem RunIn.contract (h : RunIn f z w y) (S : Set Bool) (c : β → Bool) :
    Move (Model.insert (exteriorGates S w f c)
      (plugs (entryName S f z w y) (inr ()) (cutList (order z) y (c ∘ f) false true)))
      (gauss S w c) := by
  have t := rim_common (runEdge_inj S w h.inj) y
  have v := t.contract (exteriorGates S w f c) (fun _ => gateList_tied _ _ _ _)
    (gateList_real _ _ _) (order z) (entryName S f z w y) (c ∘ f)
  rw [h.interior,exteriorGates,gateList_map,h.input,rim_output] at v
  rw [gauss_gates]
  exact .trans v (.permute (gateList_split h.inj _ _ _))

theorem RunIn.ties (h : RunIn f z w y) (S : Set Bool) (c : β → Bool) :
    TiesIn (cutList (order z) y (c ∘ f) false true)
      (punctured S f z w y c) (gauss S w c) :=
  ⟨_,inferInstance,_,_,_,.refl _,.symm (h.contract S c)⟩

theorem RunIn.one (h : RunIn f z w y) (c : β → Bool)
    (a : ∀ i, (z i).1 = b) (p : Function.Injective z)
    (t : ∀ i, (w i).1 = b) (q : Function.Injective w) :
    (punctured {b} f z w y c).value 1 = 2 := by
  have k := (h.ties {b} c).product (cutList_single _ _ _) (one_ne_zero : (1:ℝ) ≠ 0)
  rw [cut_one a p,gauss_one t q,delta] at k
  norm_num at k
  linarith

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
