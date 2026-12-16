import ArborescentTopology.AxisNeighborhood

/-!
# Descent of a potential with zero meridional period
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

attribute [local instance] radius_connected

def expand (z : I × Domain) : Domain :=
  ((⟨max (σ z.1) z.2.1.1.val,lt_of_lt_of_le (show 0 < z.2.1.1.val from z.2.1.1.prop)
    (le_max_right _ _)⟩,min z.1 z.2.1.2),z.1.val*z.2.2)

theorem expand_continuous : Continuous expand := by
  unfold expand
  fun_prop

variable {G X Y : Type} [AddCommGroup G] [TopologicalSpace X] [TopologicalSpace Y]

theorem domain_exact {c : Cochain Domain G} (h : Closed c) : Exact c := by
  let f : C(I × Domain,Domain) := ⟨expand,expand_continuous⟩
  have t := h.contract f start (fun y => by
    change expand (0,y) = start
    simp [expand,start,max_eq_left (show y.1.1.val ≤ (1:I) from le_top)])
  have e : (fun y => f (1,y)) = id := by
    funext y
    change expand (1,y) = y
    simp [expand,min_eq_right (show y.1.2 ≤ (1:I) from le_top)]
  rw [e] at t
  exact t

variable {τ : X → X} {r : X → Y} {K : Set Y} {y : Y}
variable {h : BranchMap r τ K} (w : Window h y)

namespace Window

theorem period {c : Cochain Y G} {F : Domain → G} (t : Potential (pull c w.base) F)
    (z : Domain) (k : ℤ) :
    F (z.1,z.2+k) = F z + k • (F (start.1,start.2+1) - F start) := by
  let f (z : Domain) : Domain := (z.1,z.2+1)
  have e (x : Domain) : F (f x) - F x = F (f start) - F start :=
    displacement t f (by unfold f;fun_prop) w.same x start
  have a := integer_period (fun n => F (z.1,z.2+n)) (F (f start) - F start)
    (fun n => by
      rw [← e (z.1,z.2+n)]
      simp [f,← add_assoc]) k
  simpa only [Int.cast_zero,add_zero,Prod.mk.eta] using a

theorem descend {c : Cochain Y G} {F : Domain → G} (t : Potential (pull c w.base) F)
    (a : F (start.1,start.2+1) - F start = 0) : ∃ f, Germ Kᶜ c f y := by
  have b : Function.FactorsThrough F w.base := by
    intro x z k
    obtain ⟨i,rfl⟩ := w.fibers k
    rw [w.period t,a,smul_zero,add_zero]
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff _).mp b
  refine ⟨f,?_⟩
  filter_upwards [w.local_surjection] with u i j
  obtain ⟨z,rfl,m⟩ := i j
  unfold PotentialAt
  rw [← m,eventually_map]
  exact t z

end Window

end Jones.Arborescent.Pillow.Geometry.Comparison
