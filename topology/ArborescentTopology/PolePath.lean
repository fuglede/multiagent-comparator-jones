import ArborescentTopology.PoleMotion

/-!
# A continuous pole in the complement gives a path of embeddings in three-space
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

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

open Brown

variable {x y p : RoundThree} {D : Plan α}

variable {F : I → Source → RoundThree} {L : Source → Space} {u : I → RoundThree}
    {A B : PairData}

theorem north_chart : Continuous Brown.embedPt :=
  continuous_subtype_val.comp Brown.chart.continuous

theorem north_chart_inj : Function.Injective Brown.embedPt :=
  Function.LeftInverse.injective Brown.project_embed

def projected (F : I → Source → RoundThree) (u : I → RoundThree) (t : I) (z : Source) :=
  projectPt (toPole (u t) (F t z))

theorem off_pole (e : x ≠ p) : toPole p x ≠ Brown.north :=
  fun t => e (toPole_inj p (t.trans (toPole_same p).symm))

theorem Embedded.project (h : Embedded F) (c : Continuous u) (d : ∀ t, u t ∉ range (F t)) :
    Embedded (projected F u) := by
  have a (t z) : toPole (u t) (F t z) ≠ Brown.north :=
    off_pole (fun e => d t ⟨z,e⟩)
  let v : I × Source → Brown.Away Brown.north :=
    fun z => ⟨toPole (u z.1) (F z.1 z.2),a _ _⟩
  have g : Continuous v :=
    (toPole_continuous.comp ((c.comp continuous_fst).prodMk h.1)).subtype_mk _
  refine ⟨Brown.chart.symm.continuous.comp g,fun t x y e => h.2 t (toPole_inj (u t) ?_)⟩
  exact congrArg Subtype.val (Brown.chart.symm.injective (a₁:=v (t,x)) (a₂:=v (t,y)) e)

theorem projected_at {t} (a : u t = Brown.north) (b : F t = Brown.embedPt ∘ G) :
    projected F u t = G := by
  funext z
  rw [projected,a,toPole_north,b,Function.comp_apply,Brown.project_embed]

theorem Embedded.with_pole (h : Embedded F) (c : Continuous u)
    (d : ∀ t, u t ∉ range (F t)) (l : u 0 = Brown.north) (m : u 1 = Brown.north)
    (a : F 0 = Brown.embedPt ∘ G) (b : F 1 = Brown.embedPt ∘ L)
    (p : Reads G A) (q : Reads L B) : Joined A B :=
  ⟨_,h.project c d,(projected_at l a).symm ▸ p,(projected_at m b).symm ▸ q⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
