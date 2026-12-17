import ArborescentTopology.UpperLoops

/-!
# Generation of the fundamental group by the upper bridges
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}
    {E : Type} [TopologicalSpace E] {p : E → W} {f g : W → E} {A B : Set W}

open Holonomy

namespace Layer.Caps

variable {L : Layer K} {C : Caps L} {n : ℕ}

variable (U : C.Seeds (n+1)) (S : C.Sheets r false)
attribute [local instance] simple_ball

open _root_.Path.Homotopic.Quotient

variable [CompactSpace W] [T2Space W]

theorem Seeds.contains (h : BranchMap r τ K)
    [LocallyPathConnectedSpace W] {G : Type} [Group G]
    (w : System W G) (s : Periods.Small W) (H : Subgroup G)
    (d : ∀ i, w.val (U.loop S i) ∈ H)
    (p : Route (S.left (U.sample 0)) (S.left (U.sample 0))) : w.val p ∈ H := by
  let z : Associated (G ⧸ H) (w.increment s) :=
    ⟨S.left (U.sample 0),QuotientGroup.mk 1⟩
  have c := Associated.cover (G ⧸ H) (w.flat s)
  obtain ⟨f,a,l⟩ := section_ball c S.l (U.sample 0) z rfl
  obtain ⟨g,b,m⟩ := section_ball c S.u (U.sample 0) z (U.point S 0)
  obtain ⟨u,v,j,t⟩ := U.combine S h c a b (U.match_labels S w s H a b l m d)
  have e := Associated.global w s v j p
  rw [t (Set.mem_range_self _),l] at e
  have y := (Associated.coset H (w.val p) 1).mp (by rw [one_smul];exact e)
  simpa using y

theorem Seeds.generates (h : BranchMap r τ K) (j : Standard τ)
    (H : Subgroup (FundamentalGroup W (S.left (U.sample 0))))
    (d : ∀ i, FundamentalGroup.fromPath (U.loop S i) ∈ H) : H = ⊤ := by
  have := (j.manifold h L.connected.nonempty).paths
  have := (j.extension h).local_paths
  obtain ⟨s⟩ := (j.extension h).small_loops
  obtain ⟨w,v⟩ := of_representation
    (MonoidHom.id (FundamentalGroup W (S.left (U.sample 0))))
  apply (Subgroup.eq_top_iff' _).mpr
  intro g
  have t := U.contains S h w s H (fun i => by rw [v];exact d _) g.toPath
  rw [v] at t
  exact t

include U in
/-- Agreement forced by `n+1` samples bounds the rank of the branched double by `n`. -/
theorem Seeds.generators (h : BranchMap r τ K) (j : Standard τ) (x : W) :
    ∃ f : Fin n → FundamentalGroup W x, Subgroup.closure (Set.range f) = ⊤ := by
  have := (j.manifold h L.connected.nonempty).paths
  obtain ⟨B⟩ := C.sheets h false
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (B.left (U.sample 0)) x
  let f (i) := e (FundamentalGroup.fromPath (U.loop B i))
  refine ⟨f,?_⟩
  let H := Subgroup.closure (Set.range f)
  have d : H.comap e.toMonoidHom = ⊤ :=
    U.generates B h j _ (fun i => Subgroup.subset_closure (Set.mem_range_self i))
  apply (Subgroup.eq_top_iff' _).mpr
  intro z
  obtain ⟨y,rfl⟩ := e.surjective z
  exact (Subgroup.eq_top_iff' _).mp d y

/-- A decomposition of the upper branch locus into at most `n+1` connected
sets bounds the number of generators of the branched double by `n`. -/
theorem Upper.generators (U : C.Upper (n+1)) (h : BranchMap r τ K) (j : Standard τ) (x : W) :
    ∃ f : Fin n → FundamentalGroup W x, Subgroup.closure (Set.range f) = ⊤ :=
  U.seeds.generators h j x

end Layer.Caps

end Jones.Arborescent.Pillow.Geometry.Comparison
