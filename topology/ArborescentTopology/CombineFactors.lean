import ArborescentTopology.FactorTransport

/-!
# A factor family for a binary free product
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

variable {A B C G H α β : Type} [Group A] [Group B] [Group C] [Group G] [Group H]

open Holonomy

theorem Family.in_letter (D : Family (F i) α)
    {j k : α} {x : (D.part j).carrier} {y : (D.part k).carrier}
    {c : CoprodI F} (n : x ≠ 1)
    (e : MulAut.conj c (of ((D.part j).incl x)) = of ((D.part k).incl y)) :
    j = k ∧ c ∈ ((of (M := F) (i := i)).comp (D.part j).incl).range := by
  obtain ⟨b,rfl⟩ := isolated ((map_ne_one_iff _ (D.part j).inj).mpr n) e
  rw [← of_move] at e
  obtain ⟨p,z,h⟩ := D.disjoint n (of_injective i e)
  exact ⟨p,z,congrArg of h⟩

theorem Family.capture_letter (D : Family (F i) α) {f : A →* CoprodI F}
    (k : Function.Injective f) (n : Nontrivial A) (h : FixesFactor A)
    {c : CoprodI F} (t : ∀ a, InFactor i c (f a)) :
    ∃ j, Nonempty (Inclusion f ((of (M := F) (i := i)).comp (D.part j).incl)) := by
  obtain ⟨p⟩ := Inclusion.exists_of_range (f := f) (of_injective i) c (by
    intro a
    obtain ⟨b,e⟩ := t a
    exact ⟨b,e.symm⟩)
  obtain ⟨j,⟨q⟩⟩ := D.contains p.map (p.injective k) n h
  let l := q.post (of (M := F))
  exact ⟨j,⟨l.map,l.byElt * p.byElt,fun a => by
    rw [map_mul,MulAut.mul_apply,p.eq]
    exact l.eq a⟩⟩

def Family.coprod (D : Family A α) (E : Family B β) :
    Family (CoprodI (pairGroup A B)) (α ⊕ β) where
  part := Sum.elim
    (fun i => (D.part i).map (f := of (M := pairGroup A B) (i := false)) (of_injective _))
    (fun i => (E.part i).map (f := of (M := pairGroup A B) (i := true)) (of_injective _))
  disjoint := by
    rintro (i|i) (j|j) x y c n h
    · obtain ⟨p,q⟩ := Family.in_letter (F := pairGroup A B) (i := false) D
        (j := i) (k := j) (x := x) (y := y) (c := c) n h
      exact ⟨congrArg Sum.inl p,q⟩
    · exact (Bool.false_ne_true (Reduced.separate (F := pairGroup A B) (i := false) (j := true)
        (a := (D.part i).incl x) (b := (E.part j).incl y) (x := c)
        ((map_ne_one_iff _ (D.part i).inj).mpr n) h)).elim
    · exact ((Ne.symm Bool.false_ne_true) (Reduced.separate (F := pairGroup A B) (i := true) (j := false)
        (a := (E.part i).incl x) (b := (D.part j).incl y) (x := c)
        ((map_ne_one_iff _ (E.part i).inj).mpr n) h)).elim
    obtain ⟨p,q⟩ := Family.in_letter (F := pairGroup A B) (i := true) E
      (j := i) (k := j) (x := x) (y := y) (c := c) n h
    exact ⟨congrArg Sum.inr p,q⟩
  contains := by
    intro C _ f k n h
    obtain ⟨i,c,t⟩ := h f k
    cases i
    · obtain ⟨j,p⟩ := Family.capture_letter (F := pairGroup A B) (i := false) D k n h t
      exact ⟨.inl j,p⟩
    obtain ⟨j,p⟩ := Family.capture_letter (F := pairGroup A B) (i := true) E k n h t
    exact ⟨.inr j,p⟩

def Family.join (D : Family A α) (E : Family B β) (J : FreeJoin A B G) : Family G (α ⊕ β) :=
  (D.coprod E).move J.equivalence.some.symm

end Jones.Arborescent.Pillow.Geometry.Reduced
