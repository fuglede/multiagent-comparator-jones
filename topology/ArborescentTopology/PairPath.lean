import ArborescentTopology.PairParameter

/-!
# Reducing endpoint ambiguity to a permutation and two signs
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

variable {e : Source ≃ₜ Source} {π : Equiv.Perm Bool} {v : Bool → Bool}

theorem byCircle_cont {F : Bool → I → Angle → Angle}
    (p : ∀ b, Continuous (Function.uncurry (F b))) :
    Continuous (Function.uncurry fun i => byCircle π (fun b => F b i)) := by
  let f (z : Bool × I × Angle) := (π z.1,F z.1 z.2.1 z.2.2)
  have c : Continuous f := continuous_prod_of_discrete_left.mpr
    fun b => (continuous_const (y:=π b)).prodMk (p b)
  exact c.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))

theorem change_parameter {A : Source → X} (c : Continuous A) (p : Function.Injective A)
    (e : Source ≃ₜ Source) : ∃ v, Deforms (A ∘ e) (A ∘ relabel (exchange e) v) := by
  choose v h using fun b => circle_path (onCircle e b)
  choose F a j u w using h
  refine ⟨v,fun i => A ∘ byCircle (exchange e) (fun b => F b i),
    ⟨c.comp (byCircle_cont a),fun i => p.comp (byCircle_inj fun b => j b i)⟩,?_,?_⟩
  · simp only [u,split_parameter]
  simp only [w,relabel]

variable {L : Source → Space} {D : Plan α} {E : Plan β}

theorem parameter_of_range {A B : Source → X} (a : Continuous A) (b : Continuous B)
    (i : Function.Injective A) (j : Function.Injective B) (h : range A = range B) :
    ∃ e : Source ≃ₜ Source, ∀ x, A x = B (e x) := by
  let f := (a.isClosedEmbedding i).isEmbedding.toHomeomorph
  let g := (b.isClosedEmbedding j).isEmbedding.toHomeomorph
  let k := f.trans (Homeomorph.setCongr h)
  refine ⟨k.trans g.symm,fun x => ?_⟩
  exact congrArg Subtype.val (g.apply_symm_apply (k x)).symm

def asLink (G : Source → Space) := range (Brown.embedPt ∘ G)

theorem Drawn.carries (p : Drawn G D) (q : Drawn L E)
    (t : Ambient (asLink G) (asLink L)) :
    ∃ e : Source ≃ₜ Source, Carries G (L ∘ e) := by
  obtain ⟨H,i,j⟩ := t
  unfold asLink at j
  rw [← range_comp] at j
  obtain ⟨e,w⟩ := parameter_of_range
    ((H.atTime 1).continuous.comp (north_chart.comp p.cont))
    (north_chart.comp q.cont)
    ((H.atTime 1).injective.comp (north_chart_inj.comp p.injective))
    (north_chart_inj.comp q.injective) j
  exact ⟨e,H,i,w⟩

theorem Drawn.deforms (p : Drawn G D) (q : Drawn L E)
    (t : Ambient (asLink G) (asLink L)) :
    ∃ π v, Deforms G (L ∘ relabel π v) := by
  obtain ⟨e,h⟩ := p.carries q t
  obtain ⟨v,k⟩ := change_parameter q.cont q.injective e
  exact ⟨_,v,Deforms.trans (h.in_space p) k⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
