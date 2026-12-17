import ArborescentTopology.Regroup

/-!
# Removing copies of the binary icosahedral group by a free product decomposition
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Reduced
variable {A B C D G H W X Y : Type}
    [Group A] [Group B] [Group C] [Group D] [Group G] [Group H] [Group W] [Group X] [Group Y]
    {i j k l n m : ℤ}

/-- The selected factors split off together. No decomposition of the
remaining group is required. -/
def FiveComplement (G H : Type) [Group G] [Group H] (i : ℤ) :=
  ∃ (A : Type) (_ : Group A), FiveProduct A i ∧ Nonempty (FreeJoin A H G)

def FiveSummand (G : Type) [Group G] (i : ℤ) :=
  ∃ (H : Type) (_ : Group H), FiveComplement G H i

theorem FiveComplement.keep (e : G ≃* H) : FiveComplement G H 0 :=
  ⟨Unit,inferInstance,.empty inferInstance,⟨FreeJoin.trivialLeft inferInstance e.symm⟩⟩

theorem FiveComplement.discard (a : FiveProduct G i) (h : Subsingleton H) :
    FiveComplement G H i :=
  ⟨G,_,a,⟨(FreeJoin.trivialLeft h (.refl G)).flip⟩⟩

theorem FiveComplement.join (p : FiveComplement A C i) (q : FiveComplement B D j)
    (J : FreeJoin A B G) (K : FreeJoin C D H) : FiveComplement G H (i+j) := by
  obtain ⟨X,_,l,⟨u⟩⟩ := p
  obtain ⟨Y,_,r,⟨v⟩⟩ := q
  let F := FreeJoin.letters X Y
  exact ⟨_,_,.join F l r,J.interchange u v F K⟩

theorem FiveComplement.remainder (p : FiveComplement G H i) (a : GroupCounts G n m) :
    GroupCounts H (n-i) (m-i) ∧ (i = m ↔ ¬ HasFive H) := by
  obtain ⟨_,_,f,⟨J⟩⟩ := p
  obtain ⟨u,t⟩ := count_join a J f
  refine ⟨u,?_⟩
  rw [u.detect]
  omega

theorem FiveComplement.summand (p : FiveComplement G H i) : FiveSummand G i :=
  ⟨H,_,p⟩

theorem FiveSummand.bound (p : FiveSummand G i) (h : GroupCounts G n m) :
    0 ≤ i ∧ i ≤ m := by
  obtain ⟨_,_,_,_,f,⟨J⟩⟩ := p
  exact ⟨f.count.1,(count_join h J f).2⟩

theorem FiveSummand.move (p : FiveSummand G i) (e : G ≃* H) : FiveSummand H i := by
  obtain ⟨_,_,_,_,f,⟨J⟩⟩ := p
  exact ⟨_,_,_,_,f,⟨J.transport (.refl _) (.refl _) e⟩⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
