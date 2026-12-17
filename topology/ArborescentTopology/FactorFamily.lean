import ArborescentTopology.ConjugateInclusion

/-!
# Uniqueness of the multiset of nontrivial factors detected by injections
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

variable {A B C G H α β : Type} [Group A] [Group B] [Group C] [Group G] [Group H]

structure Factor (G : Type) [Group G] where
  carrier : Type
  [group : Group carrier]
  [nontrivial : Nontrivial carrier]
  fixed : FixesFactor carrier
  incl : carrier →* G
  inj : Function.Injective incl

attribute [instance] Factor.group Factor.nontrivial

/-- Distinct indices have no conjugate nontrivial intersections. Every
injection from a group with the fixed factor property lands in a
conjugate of a listed group. -/
structure Family (G α : Type) [Group G] where
  part : α → Factor G
  disjoint : ∀ {i j : α} {x : (part i).carrier} {y : (part j).carrier} {c : G},
    x ≠ 1 → MulAut.conj c ((part i).incl x) = (part j).incl y →
      i = j ∧ c ∈ (part i).incl.range
  contains : ∀ {A : Type} [Group A] (f : A →* G), Function.Injective f → Nontrivial A →
    FixesFactor A → ∃ i, Nonempty (Inclusion f (part i).incl)

variable {D : Family G α} {E : Family G β} {i j : α}

theorem Family.separate (p : Inclusion (D.part i).incl (D.part j).incl) :
    i = j ∧ p.byElt ∈ (D.part i).incl.range := by
  obtain ⟨x,n⟩ := exists_ne (1 : (D.part i).carrier)
  exact D.disjoint n (p.eq x)

theorem Family.exhaust (p : Inclusion (D.part i).incl (D.part i).incl) :
    Function.Surjective p.map := p.onto (D.part i).inj (D.separate p).2

theorem Family.compare (D : Family G α) (E : Family G β) :
    ∃ e : α ≃ β, ∀ i, Nonempty ((D.part i).carrier ≃* (E.part (e i)).carrier) := by
  have P (i : α) := E.contains (D.part i).incl (D.part i).inj inferInstance (D.part i).fixed
  have Q (j : β) := D.contains (E.part j).incl (E.part j).inj inferInstance (E.part j).fixed
  choose f F using P
  choose g R using Q
  have u : Function.LeftInverse g f :=
    fun i => (D.separate ((F i).some.trans (R (f i)).some)).1.symm
  have v : Function.RightInverse g f :=
    fun j => (E.separate ((R j).some.trans (F (g j)).some)).1.symm
  refine ⟨⟨f,g,u,v⟩,fun i => ?_⟩
  let l := (F i).some
  have b : Nonempty (Inclusion (E.part (f i)).incl (D.part i).incl) := by
    have r := R (f i)
    rwa [u i] at r
  let r := b.some
  have k := E.exhaust (r.trans l)
  have s : Function.Surjective l.map := by
    intro x
    obtain ⟨y,e⟩ := k x
    exact ⟨r.map y,e⟩
  exact ⟨MulEquiv.ofBijective l.map ⟨l.injective (D.part i).inj,s⟩⟩

end Jones.Arborescent.Pillow.Geometry.Reduced
