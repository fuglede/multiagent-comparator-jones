import ArborescentTopology.Sectors

/-!
# The only regions meeting each half-axis are its adjacent sectors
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

open Winding

variable {F : Frame P x y} {r : ℝ} {a b : Bool} {s : ℝ}

variable (S : Sectors F r)

theorem real_coord (m : |s| < 1) : ∃ t, coord t = s := by
  obtain ⟨l,u⟩ := abs_lt.mp m
  exact ⟨⟨(s+1)/2,by constructor <;> linarith⟩,by change 2*((s+1)/2)-1 = s;ring⟩

theorem Sectors.which {z : Plane} (h : |z.1| < r) (k : |z.2| < r)
    {U} (m : U ∈ rooms P.shadow) (d : F.put z ∈ U) :
    ∃ a b, z ∈ quad r a b ∧ U = S.zone a b := by
  have t := Set.disjoint_left.mp m.2.2.1 d
  have l : z.1 ≠ 0 := by
    intro w
    obtain ⟨u,v⟩ := real_coord (k.trans S.small)
    exact t ⟨_,(F.draw true u).trans (congrArg F.put (Prod.ext w.symm v))⟩
  have u : z.2 ≠ 0 := by
    intro w
    obtain ⟨u,v⟩ := real_coord (h.trans S.small)
    exact t ⟨_,(F.draw false u).trans (congrArg F.put (Prod.ext v w.symm))⟩
  obtain ⟨i,p⟩ := sector_cases h l
  obtain ⟨j,q⟩ := sector_cases k u
  exact ⟨_,_,⟨p,q⟩,rooms_same m (S.room i j) d (S.include_quad i j ⟨p,q⟩)⟩

theorem Sectors.approach {z : Plane} (h : |z.1| < r) (k : |z.2| < r)
    {U} (m : U ∈ rooms P.shadow) (d : F.put z ∈ frontier U) {N} (w : N ∈ 𝓝 z) :
    ∃ a b, (quad r a b ∩ N).Nonempty ∧ U = S.zone a b := by
  have u := mem_closure_iff_frequently.mp (frontier_subset_closure d)
  rw [← (S.valid _ h k).2.1,frequently_map] at u
  have v : ∀ᶠ p : Plane in 𝓝 z, |p.1| < r ∧ |p.2| < r :=
    (continuousAt_fst.abs.eventually (gt_mem_nhds h)).and
      (continuousAt_snd.abs.eventually (gt_mem_nhds k))
  obtain ⟨y,⟨p,l,t⟩,e⟩ := ((u.and_eventually v).and_eventually (eventually_mem_set.mpr w)).exists
  obtain ⟨i,j,h,b⟩ := S.which l t m p
  exact ⟨i,j,⟨_,h,e⟩,b⟩

theorem sector_same (h : s ∈ sector r a) (l : s ∈ sector r b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact (lt_asymm h.1 l.2).elim | exact (lt_asymm h.2 l.1).elim

theorem Sectors.row {t : I} (a : Bool) (k : coord t ∈ sector r a) :
    P.touching (F.f false t) ⊆ {S.zone a false,S.zone a true} := by
  rintro U ⟨m,d⟩
  rw [F.draw] at d
  have b : (Prod.fst ⁻¹' sector r a : Set Plane) ∈ 𝓝 (axis false t) :=
    ((sector_open r a).preimage continuous_fst).mem_nhds k
  obtain ⟨i,j,⟨_,l,h⟩,rfl⟩ := S.approach (sector_bound k).1
    (by change |(0:ℝ)| < r;rw [abs_zero];exact S.pos) m d b
  obtain rfl := sector_same h l.1
  cases j <;> simp

theorem Sectors.col {t : I} (b : Bool) (k : coord t ∈ sector r b) :
    P.touching (F.f true t) ⊆ {S.zone false b,S.zone true b} := by
  rintro U ⟨m,d⟩
  rw [F.draw] at d
  have a : (Prod.snd ⁻¹' sector r b : Set Plane) ∈ 𝓝 (axis true t) :=
    ((sector_open r b).preimage continuous_snd).mem_nhds k
  obtain ⟨i,j,⟨_,l,h⟩,rfl⟩ := S.approach
    (by change |(0:ℝ)| < r;rw [abs_zero];exact S.pos) (sector_bound k).1 m d a
  obtain rfl := sector_same h l.2
  cases i <;> simp

end LocalCrossing

end Jones.Arborescent.Pillow.Geometry.Screen
