import ArborescentTopology.ProjectionSheet

/-!
# Orienting each local strand by the parametrized circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch

variable {K : Set RoundThree} {n : ℕ}

namespace LocalCrossing

variable (e : Angle ≃ₜ K)

def orient (b : Bool) : I ≃ₜ I := if b then Homeomorph.refl _ else symmHomeomorph

theorem orient_half (b) : orient b half = half := by
  cases b
  · exact Subtype.ext (show 1-(half:ℝ) = half by norm_num [half])
  rfl

theorem orient_twice (b t) : orient b (orient b t) = t := by
  cases b
  · exact symm_symm _
  rfl

def Ordered (f : I → K) :=
  ∃ g : I → ℝ, Continuous g ∧ StrictMono g ∧ ∀ t, e (phase (g t)) = f t

theorem order {f : I → K} (a : Continuous f) (b : Function.Injective f) :
    ∃ i, Ordered e (f ∘ orient i) := by
  let c : C(I,Angle) := ⟨_,e.symm.continuous.comp a⟩
  obtain ⟨u,h⟩ := phase_quotient.surjective (c 0)
  let g := circle_cover.liftPath c u h.symm
  have v (t) : e (phase (g t)) = f t := by
    have d : phase (g t) = e.symm (f t) := congrFun (circle_cover.liftPath_lifts c u h.symm) t
    rw [d,e.apply_symm_apply]
  have i : Function.Injective g := fun x y m =>
    b ((v _).symm.trans ((congrArg (e ∘ phase) m).trans (v _)))
  rcases g.continuous.strictMono_of_inj i with j|j
  · exact ⟨true,g,g.continuous,j,v⟩
  exact ⟨false,g ∘ σ,g.continuous.comp symmHomeomorph.continuous,
    fun _ _ h => j (symm_lt_symm.mpr h),fun t => v _⟩

theorem Ordered.cont {e : Angle ≃ₜ K} {f : I → K} (a : Ordered e f) : Continuous f := by
  obtain ⟨g,b,_,v⟩ := a
  rw [← show e ∘ phase ∘ g = f from funext v]
  exact e.continuous.comp (phase_quotient.continuous.comp b)

theorem Ordered.interior {e : Angle ≃ₜ K} {f : I → K} (a : Ordered e f)
    {t : I} (l : 0 < t) (u : t < 1) :
    Set.range f ∈ 𝓝 (f t) := by
  obtain ⟨g,b,m,v⟩ := a
  have r : Set.range g ∈ 𝓝 (g t) :=
    mem_of_superset (Icc_mem_nhds (m l) (m u)) (intermediate_value_univ _ _ b)
  rw [← show e ∘ phase ∘ g = f from funext v,Set.range_comp,Set.range_comp]
  exact e.isOpenMap.image_mem_nhds (phase_quotient.isOpenMap.image_mem_nhds r)

theorem through {f : I → K} (e : Angle ≃ₜ K) (a : Continuous f) (b : Function.Injective f) :
    Set.range f ∈ 𝓝 (f half) := by
  obtain ⟨i,u⟩ := order e a b
  have v := u.interior (t := half) (by exact_mod_cast (show (0:ℝ) < half by norm_num [half]))
    (by exact_mod_cast (show (half:ℝ) < 1 by norm_num [half]))
  rwa [Set.range_comp,Set.range_eq_univ.mpr (orient i).surjective,Set.image_univ,
    Function.comp_apply,orient_half] at v

end LocalCrossing

end Jones.Arborescent.Pillow.Geometry.Screen
