import ArborescentTopology.IntrinsicCounts

/-!
# Comparing standard covers on an open set where the two branch sets agree
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

attribute [local instance] radius_connected

variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [T2Space S]
    {τ : X → X} {ρ : Y → Y} {r : X → S} {s : Y → S} {K L U : Set S} {y : S}
    (C : Colors r τ K) (D : Colors s ρ L)

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [T2Space S] in
theorem germ_change {a : Cochain S Bit} {f : S → Bit}
    (m : ∀ᶠ z in 𝓝 y, z ∈ K ↔ z ∈ L) (u : Germ Kᶜ a f y) :
    Germ Lᶜ a f y := by
  filter_upwards [m,u] with z h t k
  exact t (fun v => k (h.mp v))

omit [CompactSpace X] [T2Space X] in
theorem period_other {h : BranchMap r τ K} (w : Window h y)
    (b : Standard ρ) (k : y ∈ K) (m : ∀ᶠ z in 𝓝 y, z ∈ K ↔ z ∈ L)
    (v : ∀ z, w.base z ∉ L) :
    ∃ F, Potential (pull D.c w.base) F ∧ F (start.1,start.2+1) - F start = 1 := by
  obtain ⟨F,t⟩ := domain_exact (D.closed w.continuous v)
  refine ⟨F,t,?_⟩
  rcases bit_cases (F (start.1,start.2+1) - F start) with e|e
  · obtain ⟨f,u⟩ := w.descend t e
    exact (D.no_germ b (m.self_of_nhds.mp k) (germ_change m u)).elim
  exact e

theorem germ_compare (a : Standard τ) (b : Standard ρ) (m : ∀ᶠ z in 𝓝 y, z ∈ K ↔ z ∈ L) :
    ∃ f, Germ Kᶜ (C.c - D.c) f y := by
  by_cases k : y ∈ K
  · obtain ⟨w,v⟩ := window C.branch a k
      (show {z | z ∈ K ↔ z ∈ L} ∈ 𝓝 y from m)
    obtain ⟨F,t,e⟩ := C.period_one w a k
    obtain ⟨G,u,d⟩ := period_other D w b k m
      (fun z j => w.unbranched z ((show w.base z ∈ K ↔ w.base z ∈ L from v (spiral z)).mpr j))
    apply w.descend (c := C.c - D.c) (F := F - G) (t.sub u)
    simp only [Pi.sub_apply,sub_sub_sub_comm _ (G _) (F start),e,d,sub_self]
  obtain ⟨F,t⟩ := C.local_potential k
  obtain ⟨G,u⟩ := D.local_potential (mt m.self_of_nhds.mpr k)
  refine ⟨F-G,?_⟩
  filter_upwards [t,u] with z i j _
  exact i.sub j

end Jones.Arborescent.Pillow.Geometry.Comparison
