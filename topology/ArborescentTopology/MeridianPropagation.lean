import ArborescentTopology.SmallMeridian

/-!
# Local extendibility of a character propagates along the branch circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]

open Comparison
open Periods (Potential PotentialAt Closed)

attribute [local instance] radius_connected

variable {V : Type} [AddCommGroup V] {τ : X → X} {r : X → Y} {K : Set Y}
    {y : Y} {h : BranchMap r τ K} {c : Cochain Y V}

def RegularAt (K : Set Y) (c : Cochain Y V) (x : Y) := ∃ f, Germ Kᶜ c f x

def OffClosed (K : Set Y) (c : Cochain Y V) :=
  ∀ x ∉ K, ∃ f, ∀ᶠ z in 𝓝 x, PotentialAt c f z

theorem OffClosed.pull (b : OffClosed K c) {i : W → Y} (d : Continuous i)
    (k : ∀ z, i z ∉ K) : Closed (Periods.pull c i) := by
  intro z
  obtain ⟨f,t⟩ := b _ (k z)
  exact ⟨f ∘ i,(d.continuousAt.eventually t).mono
    (fun _ q => q.pullback d.continuousAt rfl)⟩

theorem axis_regular (w : Window h y) (a : OffClosed K c)
    {z : Block} (k : r (w.put z) ∈ K) (j : RegularAt K c (r (w.put z))) :
    RegularAt K c y := by
  obtain ⟨f,b⟩ := j
  obtain ⟨F,u⟩ := domain_exact (a.pull w.continuous w.unbranched)
  apply w.descend u
  let U := {x | x ∈ Kᶜ → PotentialAt c f x}
  obtain ⟨d,v⟩ := small_loop w k (show U ∈ 𝓝 _ from b)
  let L := orbitAt d z.2
  have p := w.continuous.comp (orbit_cont d z.2)
  have l : Potential (pull c (w.base ∘ L)) (f ∘ (w.base ∘ L)) :=
    fun t => (v t (w.unbranched _)).pullback p.continuousAt rfl
  have e := (u.pullback (orbit_cont d z.2)).unique l 0 1
  let x := L 0
  have m : L 1 = (x.1,x.2+1) := by
    dsimp [L,orbitAt,x]
    simp
  change F (L 1) - F x = f (w.base (L 1)) - f (w.base x) at e
  rw [m,w.same,sub_self] at e
  have t := w.period u x 1
  rw [Int.cast_one,one_smul,sub_eq_zero.mp e] at t
  exact (add_left_cancel ((add_zero (F x)).trans t)).symm

theorem regular_near (b : Standard τ) (u : BranchMap r τ K) (a : OffClosed K c)
    (k : y ∈ K) : ∀ᶠ z in 𝓝[K] y, RegularAt K c y ↔ RegularAt K c z := by
  obtain ⟨w,_⟩ := window u b k univ_mem
  have e : r '' Set.range w.put ∈ 𝓝 y := by
    rw [← congrArg nhds w.center]
    exact u.openMap.image_mem_nhds w.near
  have l : ∀ᶠ z in 𝓝 y, RegularAt K c y → RegularAt K c z := by
    by_cases v : RegularAt K c y
    · obtain ⟨f,g⟩ := v
      exact (eventually_eventually_nhds.mpr g).mono fun _ q _ => ⟨f,q⟩
    exact Eventually.of_forall fun _ t => (v t).elim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds e,
    l.filter_mono nhdsWithin_le_nhds] with z d f t
  obtain ⟨_,⟨x,rfl⟩,rfl⟩ := f
  exact ⟨t,axis_regular w a d⟩

theorem propagate (b : Standard τ) (u : BranchMap r τ K) (a : OffClosed K c)
    (i : IsPreconnected K) (k : y ∈ K) (j : RegularAt K c y) (x : Y) : RegularAt K c x := by
  by_cases e : x ∈ K
  · exact (i.induction₂ (fun z w => RegularAt K c z ↔ RegularAt K c w)
      (fun _ h => regular_near b u a h) (fun _ _ _ _ _ _ => Iff.trans)
      (fun _ _ _ _ => Iff.symm) k e).mp j
  obtain ⟨f,t⟩ := a x e
  exact ⟨f,t.mono fun _ q _ => q⟩

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
