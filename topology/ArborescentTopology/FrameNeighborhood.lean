import ArborescentTopology.OrientedFrame

/-!
# Controlling all the strands near the centre of a crossing chart
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch

variable {K : Set RoundThree} {n : ℕ}

namespace LocalCrossing

variable {P : Projection K n} {x y : K}

variable (F : Frame P x y) (e : Angle ≃ₜ K)

include F in
theorem Frame.exhaust (d : x ≠ y) (z : K) (j : P.project z = P.project x) : z = x ∨ z = y := by
  have t : P.project y = P.project x :=
    (congrArg P.project F.second.symm).trans
      ((F.draw true _).trans ((congrArg F.put (axis_half true)).trans F.center))
  rcases P.binary _ z.prop _ x.prop _ y.prop (P.project_eq.mp j)
      (P.project_eq.mp (j.trans t.symm)) with a|a|a
  · exact .inl (Subtype.ext a)
  · exact .inr (Subtype.ext a)
  exact (d (Subtype.ext a)).elim

include e in
theorem Frame.surround (d : x ≠ y) (U : Set K) (a : U ∈ 𝓝 x) (b : U ∈ 𝓝 y) :
    ∀ᶠ u in 𝓝 (0:Plane), ∀ z, P.project z = F.put u → z ∈ U := by
  have := e.compactSpace
  have v := P.project_cont.isClosedMap _ (isOpen_interior (s := U)).isClosed_compl
  have m : F.put 0 ∉ P.project '' (interior U)ᶜ := by
    rintro ⟨z,k,h⟩
    rcases F.exhaust d z (h.trans F.center) with g|g
    · exact k (g.symm ▸ mem_interior_iff_mem_nhds.mpr a)
    exact k (g.symm ▸ mem_interior_iff_mem_nhds.mpr b)
  have w : ContinuousAt F.put 0 := F.near.self_of_nhds.2.le
  filter_upwards [w (v.isOpen_compl.mem_nhds m)] with u h z k
  by_contra l
  exact h ⟨z,fun r => l (interior_subset r),k⟩

def Frame.Valid (u : Plane) :=
  F.get (F.put u) = u ∧ map F.put (𝓝 u) = 𝓝 (F.put u) ∧
    ∀ z : K, P.project z = F.put u ↔ ∃ b t, z = F.f b t ∧ u = axis b t

include e in
theorem Frame.valid (d : x ≠ y) : ∀ᶠ u in 𝓝 (0:Plane), F.Valid u := by
  let U := ⋃ i, Set.range (F.f i)
  have v (i) : U ∈ 𝓝 (F.f i half) :=
    mem_of_superset (through e (F.cont i) (F.inj i)) (Set.subset_iUnion (fun i => Set.range (F.f i)) i)
  have k := F.surround e d U (F.first ▸ v false) (F.second ▸ v true)
  filter_upwards [F.near,k] with u h j
  refine ⟨h.1,h.2,fun z => ⟨fun p => ?_,?_⟩⟩
  · obtain ⟨b,t,rfl⟩ := Set.mem_iUnion.mp (j z p)
    exact ⟨b,t,rfl,h.1.symm.trans ((congrArg F.get p.symm).trans (F.trace _ _))⟩
  rintro ⟨b,t,rfl,rfl⟩
  exact F.draw _ _

include e in
theorem Frame.square (d : x ≠ y) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ u : Plane, |u.1| < r → |u.2| < r → F.Valid u := by
  obtain ⟨s,a,b⟩ := Metric.mem_nhds_iff.mp (F.valid e d)
  obtain ⟨r,l,v⟩ := exists_between (lt_min a zero_lt_one)
  refine ⟨r,l,(lt_min_iff.mp v).2,fun u j k => b (Metric.mem_ball.mpr ?_)⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact (show max |u.1-0| |u.2-0| < r by simpa using max_lt j k).trans (lt_min_iff.mp v).1

theorem Frame.off {u} (h : F.Valid u) (l : u.1 ≠ 0) (r : u.2 ≠ 0) : F.put u ∉ P.shadow := by
  rintro ⟨z,m⟩
  obtain ⟨(_|_),t,_,e⟩ := (h.2.2 z).mp m
  · exact r (congrArg Prod.snd e)
  exact l (congrArg Prod.fst e)

end LocalCrossing

end Jones.Arborescent.Pillow.Geometry.Screen
