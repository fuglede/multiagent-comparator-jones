import ArborescentTopology.OneSidedBall

/-!
# A collared compact side embedded in the three-sphere is a ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball

variable {X : Type} [TopologicalSpace X]

def CollaredSide (b : Boundary → X) :=
  ∃ h : I × Boundary → X, IsEmbedding h ∧ IsOpen (h '' {z | 0 < z.1}) ∧ ∀ x, h (1,x) = b x

variable [CompactSpace X] [T2Space X] {b : Boundary → X}

/- Collapse everything beyond the collar onto the centre of the model ball. -/
omit [CompactSpace X] in
theorem CollaredSide.collapse (v : CollaredSide b) :
    ∃ f : X → Ball, Continuous f ∧ Function.Surjective f ∧
      (∀ x y, f x = f y → f x ≠ origin → x = y) ∧ (∀ p, f (b p) = pt 1 p) ∧
      f ⁻¹' Ball.edgeᶜ = (Set.range b)ᶜ := by
  obtain ⟨h,j,o,z⟩ := v
  let f := Function.extend h (fun t => pt t.1 t.2) (fun _ => origin)
  have a (x) : f (h x) = pt x.1 x.2 := j.injective.extend_apply _ _ _
  have l (x) (w : x ∉ Set.range h) : f x = origin := Function.extend_apply' _ _ _ w
  have g : Set.EqOn f (fun _ => origin) (h '' {z | 0 < z.1})ᶜ := by
    intro x u
    by_cases w : x ∈ Set.range h
    · obtain ⟨⟨t,p⟩,rfl⟩ := w
      have e : t = 0 := le_antisymm (le_of_not_gt (fun b => u ⟨(t,p),b,rfl⟩)) t.prop.1
      rw [a]
      exact e.symm ▸ origin_pt p
    exact l _ w
  have m : ContinuousOn f (Set.range h) := on_range j.continuous (by
    rw [show f ∘ h = fun t => pt t.1 t.2 from funext a]
    exact pt_continuous)
  have c := m.union_of_isClosed (continuous_const.continuousOn.congr g)
    (isCompact_range j.continuous).isClosed o.isClosed_compl
  rw [show Set.range h ∪ (h '' {z | 0 < z.1})ᶜ = Set.univ from
    Set.eq_univ_of_forall (fun _ => or_iff_not_imp_right.mpr
      (fun u => Set.image_subset_range h _ (not_not.mp u))),continuousOn_univ] at c
  have k (x y) (d : f x = f y) (n : f x ≠ origin) : x = y := by
    obtain ⟨⟨t,p⟩,rfl⟩ := not_not.mp (mt (l _) n)
    obtain ⟨⟨s,r⟩,rfl⟩ := not_not.mp (mt (l y) (show f y ≠ origin by rwa [← d]))
    rw [a,a] at d
    rcases pt_eq.mp d with ⟨e,w|w⟩
    · exact (n ((a _).trans (w.symm ▸ origin_pt p))).elim
    exact congrArg h (Prod.ext e w)
  have at_one (p) : f (b p) = pt 1 p := by rw [← z];exact a _
  refine ⟨f,c,?_,k,at_one,?_⟩
  · intro x
    obtain ⟨y,e⟩ := pt_onto x
    exact ⟨h y,(a _).trans e⟩
  rw [Set.preimage_compl]
  apply congrArg (fun S : Set X => Sᶜ)
  ext x
  rw [Set.mem_preimage,mem_edge]
  constructor
  · rintro ⟨p,d⟩
    have e : f x ≠ origin := fun n => origin_inside ((mem_edge _).mpr ⟨p,d.trans n⟩)
    exact ⟨p,(k _ _ (d.symm.trans (at_one p).symm) e).symm⟩
  rintro ⟨p,rfl⟩
  exact ⟨p,(at_one p).symm⟩

theorem CollaredSide.ball (v : CollaredSide b) {i : X → RoundThree}
    (j : IsEmbedding i) (o : IsOpen (i '' (Set.range b)ᶜ)) :
    ∃ h : X ≃ₜ Ball, ∀ p, h (b p) = pt 1 p := by
  let : MetricSpace X := (MetricSpace.induced _ j.injective inferInstance).replaceTopology
    j.toIsInducing.eq_induced
  obtain ⟨f,c,s,t,g,k⟩ := v.collapse
  obtain ⟨h,l⟩ := one_sided (show CoreMap f from ⟨c,s,t⟩) j (by rwa [k])
  exact ⟨h,fun p => (l _ ((mem_edge _).mpr ⟨p,(g p).symm⟩)).trans (g p)⟩

end Jones.Arborescent.Pillow.Geometry.Brown
