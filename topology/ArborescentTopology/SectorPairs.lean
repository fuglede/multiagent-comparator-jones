import ArborescentTopology.SectorRooms

/-!
# The pairs of regions along all four ends of a crossing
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

theorem axis_unique {i j : Bool} {s t : I} (a : coord s ≠ 0) (h : axis i s = axis j t) :
    i = j ∧ s = t := by
  by_cases b : i = j
  · subst j
    exact ⟨rfl,axis_inj i h⟩
  cases i <;> cases j <;> first | exact (b rfl).elim | exact (a (congrArg Prod.fst h)).elim |
    exact (a (congrArg Prod.snd h)).elim

include S e in
theorem Sectors.two (i : Bool) {t : I} (k : coord t ∈ sector r a) :
    (P.touching (F.f i t)).ncard = 2 := by
  have n := (sector_bound k).1
  have q : |(0:ℝ)| < r := by rw [abs_zero];exact S.pos
  have v : F.Valid (axis i t) := S.valid _ (by cases i;exact n;exact q) (by cases i;exact q;exact n)
  obtain ⟨D⟩ := P.list
  apply P.regular_point D e
  intro z l
  obtain ⟨j,s,rfl,h⟩ := (v.2.2 z).mp (l.trans (F.draw _ _))
  obtain ⟨rfl,rfl⟩ := axis_unique (sector_bound k).2 h
  rfl

theorem pair_eq {X : Type} {s : Set X} {x y : X} (k : s.ncard = 2)
    (b : s ⊆ {x,y}) : s = {x,y} ∧ x ≠ y := by
  have w : ({x,y} : Set X).Finite := (Set.finite_singleton y).insert _
  have v : ({x,y} : Set X).ncard ≤ 2 := by simpa using Set.ncard_insert_le x {y}
  have t := Set.eq_of_subset_of_ncard_le b (v.trans k.ge) w
  refine ⟨t,?_⟩
  intro d
  rw [t,d,Set.pair_eq_singleton,Set.ncard_singleton] at k
  omega

include e in
theorem Sectors.row_eq {t : I} (k : coord t ∈ sector r a) :
    P.touching (F.f false t) = {S.zone a false,S.zone a true} ∧ S.zone a false ≠ S.zone a true :=
  pair_eq (S.two e false k) (S.row a k)

include e in
theorem Sectors.col_eq {t : I} (k : coord t ∈ sector r b) :
    P.touching (F.f true t) = {S.zone false b,S.zone true b} ∧ S.zone false b ≠ S.zone true b :=
  pair_eq (S.two e true k) (S.col b k)

theorem sample (h : 0 < r) (u : r < 1) (b) : ∃ t, coord t ∈ sector r b := by
  obtain ⟨z,k⟩ := (sector_connected h b).nonempty
  obtain ⟨t,l⟩ := real_coord ((sector_bound k).1.trans u)
  exact ⟨t,l.symm ▸ k⟩

include e in
theorem Sectors.distinct (b : Bool) :
    S.zone b false ≠ S.zone b true ∧ S.zone false b ≠ S.zone true b := by
  obtain ⟨_,k⟩ := sample S.pos S.small b
  exact ⟨(S.row_eq e k).2,(S.col_eq e k).2⟩

end LocalCrossing

end Jones.Arborescent.Pillow.Geometry.Screen
