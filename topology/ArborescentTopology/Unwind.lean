import ArborescentTopology.SewPeriods

/-!
# Potentials upstairs and prescribed increments on the period-two circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Patch

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]
variable {p : X → Y} {a : Cochain Y G} {F : X → G}

theorem exact_down (q : IsOpenQuotientMap p) (h : Potential (pull a p) F)
    (e : ∀ x y, p x = p y → F x = F y) : Exact a := by
  let f := F ∘ Function.surjInv q.surjective
  have v (x) : f (p x) = F x := e _ _ (Function.rightInverse_surjInv q.surjective _)
  refine ⟨f,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := q.surjective y
  rw [PotentialAt,← q.map_nhds_eq x,eventually_map]
  filter_upwards [h x] with z d
  rw [v,v]
  exact d

theorem closed_down (q : IsLocalHomeomorph p) (s : Function.Surjective p)
    (h : Closed (pull a p)) : Closed a := by
  intro y
  obtain ⟨x,rfl⟩ := s y
  obtain ⟨f,t⟩ := h x
  let v := q.localInverseAt x
  have m : p x ∈ v.source := q.apply_self_mem_localInverseAt_source
  have b : ∀ᶠ u in 𝓝 (p x), PotentialAt (pull a p) f (v u) := by
    apply (v.continuousAt m).eventually
    rwa [show v (p x) = x from q.localInverseAt_apply_self]
  refine ⟨f ∘ v,?_⟩
  filter_upwards [b,v.open_source.mem_nhds m] with u c d
  have e := c.pullback (v.continuousAt d) rfl
  filter_upwards [e,v.open_source.mem_nhds d] with z l w
  have o : p (v u) = u := q.apply_localInverseAt_of_mem d
  have b : p (v z) = z := q.apply_localInverseAt_of_mem w
  simpa only [pull,Function.comp_apply,o,b] using l

def winding (g : G) (t : ℝ) := ⌊t/2⌋ • g

theorem winding_period (g : G) (t : ℝ) (k : ℤ) :
    winding g (t+2*k) = winding g t + k • g := by
  rw [winding,winding,show (t+2*k)/2 = t/2+k by ring,Int.floor_add_intCast,add_zsmul]

def little := circle_cover.isLocalHomeomorph.localInverseAt 0

def turnCount (g : G) : Cochain Angle G := fun a b =>
  let t := Function.surjInv phase_quotient.surjective a
  winding g (t + little (b-a)) - winding g t

theorem little_near : ∀ᶠ t in 𝓝 (0:ℝ), little (phase t) = t := by
  filter_upwards [little.open_target.mem_nhds
    (show (0:ℝ) ∈ little.target from circle_cover.isLocalHomeomorph.self_mem_localInverseAt_target)]
    with t e
  have j := little.right_inv e
  rw [show ⇑little.symm = phase from circle_cover.isLocalHomeomorph.localInverseAt_symm _] at j
  exact j

theorem winding_potential (g : G) : Potential (pull (turnCount g) phase) (winding g) := by
  intro t
  have e : ∀ᶠ u in 𝓝 t, little (phase (u-t)) = u-t :=
    (continuousAt_id.sub continuousAt_const).eventually (by
      change ∀ᶠ v in 𝓝 (t-t), little (phase v) = v
      rw [sub_self]
      exact little_near)
  obtain ⟨k,v⟩ := phase_iff.mp (Function.rightInverse_surjInv phase_quotient.surjective (phase t))
  filter_upwards [e] with u d
  change little (phase u - phase t) = _ at d
  simp only [pull,turnCount,d,v]
  rw [show t+2*k+(u-t) = u+2*k by ring,winding_period,winding_period,add_sub_add_right_eq_sub]

theorem turn_closed (g : G) : Closed (turnCount g) :=
  closed_down circle_cover.isLocalHomeomorph phase_quotient.surjective
    (Exact.closed ⟨_,winding_potential g⟩)

end Jones.Arborescent.Pillow.Geometry.Periods
