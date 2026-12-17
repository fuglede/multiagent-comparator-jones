import ArborescentTopology.ExitVisible

/-!
# Simultaneous last exits of finitely many arms in positive coordinates
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace ExitOrder

open CircuitOrder

variable {x y z : Plane} {a b r s : ℝ} {u v w : Angle}

variable {f : ℝ → Plane} {d t : ℝ} {Q : Plane → Plane} {U : Set Plane}

theorem Radial.exits (a : Radial Q x f d v U) (c : Continuous Q) (o : Q x = 0)
    (j : U ∈ 𝓝 x) (i : InjOn Q U) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ t u, Last x f d r t u ∧
      Clear (Q ∘ Sense.around x r) u ∧ arg (Q (Sense.around x r u)) = v := by
  have b := (a.along d ⟨a.pos,le_rfl⟩).1
  have k : f d ≠ x := fun e => b ((congrArg Q e).trans o)
  have q : SumBall.norm (Q x) < SumBall.norm (Q (f d)) := by
    rw [o];simpa [SumBall.norm] using norm_pos b
  have s := (show Continuous SumBall.norm by unfold SumBall.norm;fun_prop).comp c
  have p := around_small x ((show ∀ᶠ y in 𝓝 x, y ∈ U from j).and
    ((s.tendsto x).eventually (gt_mem_nhds q)))
  filter_upwards [self_mem_nhdsWithin,last_exit a.cont a.pos a.start k,p] with r h e l
  obtain ⟨t,u,y⟩ := e
  have w := a.along t ⟨y.inside.1,y.inside.2.le⟩
  have m : Function.Injective (Q ∘ Sense.around x r) :=
    fun z v g => (translated x h).inj (i (l z).1 (l v).1 g)
  refine ⟨t,u,y,clear_of_outer m (by rw [Function.comp_apply,← y.endpt];exact w.1) ?_,
    by rw [← y.endpt];exact w.2⟩
  rw [Function.comp_apply,← y.endpt,w.2]
  exact fun _ d => a.outer c i y h l d

variable {α : Type} [Finite α] {A : α → ℝ → Plane} {D : α → Angle}

structure Exits (x : Plane) (A : α → ℝ → Plane) (D : α → Angle) (d r : ℝ)
    (T : α → ℝ) (W : α → I → Angle) : Prop where
  pos : 0 < r
  last : ∀ i, Last x (A i) d r (T i) (W i 1)
  cont : ∀ i, Continuous (W i)
  start : ∀ i, W i 0 = D i
  distinct : ∀ t, Function.Injective (fun i => W i t)

theorem radial_exits (h : Positive Q x) (j : U ∈ 𝓝 x) (i : InjOn Q U)
    (l : Function.Injective D) (a : ∀ i, Radial Q x (A i) d (D i) U) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ T W, Exits x A D d r T W := by
  have q := eventually_all.mpr fun k => (a k).exits h.1 h.2.1 j i
  filter_upwards [self_mem_nhdsWithin,h.sweeps,q] with r p b u
  choose T z v c e using u
  obtain ⟨k,g,o,w⟩ := b
  refine ⟨T,fun i => k (z i),p,fun i => ?_,fun i => g _,fun i => (o _).1.trans (e i),?_⟩
  · rw [(o _).2];exact v i
  intro t i j y
  by_contra f
  have m : z i ≠ z j := fun b => f (l (by rw [← e i,← e j,b]))
  exact w _ _ (c i) (c j) m t y

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
