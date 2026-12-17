import ArborescentTopology.TileStrands

/-!
# The two endpoint resolutions agree with the labels on the crossing tile
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

open Diagram

variable {i j : Bool} {V W Z : Set Ball} {d e : Diagram}

attribute [local irreducible] Ball.pt wedge slice SumBall.embed Three.round

variable {l m : Ball → Bool}

def sample (l : Ball → Bool) (x : Bool × I) :=
  if x.2 < half then l (terminal x.1 false) else l (terminal x.1 true)

theorem sample_cont (l : Ball → Bool) : ContinuousOn (sample l) punched := by
  rintro ⟨b,t⟩ (u : t ≠ half)
  have q : ∀ᶠ z : Bool × I in 𝓝 (b,t), z.1 = b :=
    continuousAt_fst.eventually (isOpen_discrete ({b} : Set Bool) |>.eventually_mem (mem_singleton _))
  apply ContinuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne u with h|h
  · apply (continuousAt_const (y := l (terminal b false))).congr_of_eventuallyEq
    filter_upwards [q,continuousAt_snd.eventually (gt_mem_nhds h)] with z a e
    simp [sample,a,show z.2 < half from e]
  apply (continuousAt_const (y := l (terminal b true))).congr_of_eventuallyEq
  filter_upwards [q,continuousAt_snd.eventually (lt_mem_nhds h)] with z a e
  simp [sample,a,(show half < z.2 from e).not_gt]

theorem sample_agree (p : ContinuousOn l (singles i).cut) (b t) (u : t ≠ half) :
    l (thread i b t) = sample l (b,t) := by
  rcases lt_or_gt_of_ne u with h|h
  · have c : ContinuousOn (l ∘ thread i b) (Iio half) :=
      p.comp (thread_cont _ _).continuousOn (fun _ z => (singles i).on_cut (ne_of_lt z) () b)
    have k := isPreconnected_Iio.constant c (mem_Iio.mpr h) (mem_Iio.mpr half_inside.1)
    rw [sample,ite_eq_left h,← thread_end i]
    exact k
  have c : ContinuousOn (l ∘ thread i b) (Ioi half) :=
    p.comp (thread_cont _ _).continuousOn (fun _ z => (singles i).on_cut (ne_of_gt z) () b)
  have k := isPreconnected_Ioi.constant c (mem_Ioi.mpr h) (mem_Ioi.mpr half_inside.2)
  rw [sample,ite_eq_right h.not_gt,← thread_end i]
  exact k

theorem cut_uniq (p : ContinuousOn l (singles i).cut) (q : ContinuousOn m (singles i).cut)
    (h : EqOn l m (range corner)) : EqOn l m (singles i).cut := by
  rw [cut_tile]
  rintro _ ⟨⟨b,t⟩,u,rfl⟩
  have e : sample l (b,t) = sample m (b,t) := by
    unfold sample
    split <;> exact h (terminal_mem ..)
  exact (sample_agree p b t u).trans (e.trans (sample_agree q b t u).symm)

theorem tile_extend (i) (s : Unit → Bool) (p : tests (s ()) l) :
    ∃ m, ((singles i).rule s).allows m ∧ EqOn m l (range corner) := by
  let f := Function.extend (pairThread i) (sample l) l
  have r : f ∘ pairThread i = sample l := Function.extend_comp (pair_embedding i).injective _ _
  have j (b d) : f (terminal b d) = l (terminal b d) := by
    have e : f (thread i b (bit d)) = sample l (b,bit d) := congrFun r (b,bit d)
    rw [thread_end] at e
    rw [e]
    cases d
    · exact ite_eq_left half_inside.1
    exact ite_eq_right half_inside.2.not_gt
  refine ⟨f,⟨?_,(mates_iff ..).mpr (fun b d =>
    (j b d).trans ((p b d).trans (j _ _).symm))⟩,?_⟩
  · rw [cut_tile,(pair_embedding i).isInducing.continuousOn_image_iff,r]
    exact sample_cont _
  rintro _ ⟨z,rfl⟩
  obtain ⟨b,d,h⟩ := terminal_range z
  exact h ▸ j b d

theorem tile_same (i) (s : Unit → Bool) :
    Rule.Same ((singles i).rule s) (Rule.plain (Resolution.basic (s ()))) (range corner) :=
  ⟨singles_end i,basic_edge _,⟨fun _ h => basic_extend ((mates_iff ..).mp h.2),
      fun p q => basic_uniq _ p q⟩,⟨fun _ h => tile_extend i s (basic_tests _ h),
      fun p q => cut_uniq p.1 q.1⟩⟩

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
