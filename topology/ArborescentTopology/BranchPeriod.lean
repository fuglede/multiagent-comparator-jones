import ArborescentTopology.LocalPeriod

/-!
# The transition cocycle has period one about each branch axis
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

attribute [local instance] radius_connected

variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
variable {τ : X → X} {ρ : Y → Y} {r : X → S} {s : Y → S} {K : Set S} {y : S}
variable (C : Colors r τ K) (D : Colors s ρ K)

namespace Colors

theorem no_germ (a : Standard τ) (k : y ∈ K) {f : S → Bit}
    (j : Germ Kᶜ C.c f y) : False := by
  let U := {u | u ∈ Kᶜ → PotentialAt C.c f u}
  obtain ⟨w,t⟩ := window C.branch a k (show U ∈ 𝓝 y from j)
  have b : Potential (pull C.c w.base) (C.label ∘ w.path) :=
    fun z => (C.records _ (w.unbranched z)).pullback w.path_continuous.continuousAt rfl
  have d : Potential (pull C.c w.base) (f ∘ w.base) :=
    fun z => (t (spiral z) (w.unbranched z)).pullback w.continuous.continuousAt rfl
  have e := b.unique d start (start.1,start.2+1)
  simp only [Function.comp_apply,w.path_turn,w.same,C.change _ (w.unbranched start),
    add_sub_cancel_left,sub_self] at e
  exact one_ne_zero e

variable [CompactSpace X] [T2Space X] [T2Space S]

theorem period_one {h : BranchMap s ρ K} (w : Window h y)
    (a : Standard τ) (k : y ∈ K) :
    ∃ F, Potential (pull C.c w.base) F ∧ F (start.1,start.2+1) - F start = 1 := by
  obtain ⟨F,t⟩ := domain_exact (C.closed w.continuous w.unbranched)
  refine ⟨F,t,?_⟩
  rcases bit_cases (F (start.1,start.2+1) - F start) with e|e
  · obtain ⟨f,m⟩ := w.descend t e
    exact (C.no_germ a k m).elim
  exact e

variable [CompactSpace Y] [T2Space Y]

theorem difference (a : Standard τ) (b : Standard ρ) (y : S) :
    ∃ f, Germ Kᶜ (C.c - D.c) f y := by
  by_cases k : y ∈ K
  · obtain ⟨w,_⟩ := window C.branch a k univ_mem
    obtain ⟨F,t,e⟩ := C.period_one w a k
    obtain ⟨G,u,d⟩ := D.period_one w b k
    apply w.descend (c := C.c - D.c) (F := F - G) (t.sub u)
    simp only [Pi.sub_apply,sub_sub_sub_comm _ (G _) (F start),e,d,sub_self]
  obtain ⟨F,t⟩ := C.local_potential k
  obtain ⟨G,u⟩ := D.local_potential k
  refine ⟨F-G,?_⟩
  filter_upwards [t,u] with z m n _
  exact m.sub n

end Colors

end Jones.Arborescent.Pillow.Geometry.Comparison
