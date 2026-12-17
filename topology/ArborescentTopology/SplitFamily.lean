import ArborescentTopology.SphereRecognition

/-!
# Recovering the factor families of both sides of any free product
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

variable {A B C G H α β : Type} [Group A] [Group B] [Group C] [Group G] [Group H]

open Holonomy

namespace Family

variable (D : Family (CoprodI F) α)

/-- Indices whose factors embed in a conjugate of the selected side. -/
abbrev OnSide (i : Bool) :=
  {a : α // Nonempty (Inclusion (D.part a).incl (of (M := F) (i := i)))}

def inside (a : D.OnSide i) :
    Inclusion (D.part a.val).incl (of (M := F) (i := i)) := a.prop.some

def sideFactor (a : D.OnSide i) : Factor (F i) :=
  ⟨(D.part a.val).carrier,(D.part a.val).fixed,(D.inside a).map,
    (D.inside a).injective (D.part a.val).inj⟩

theorem side_disjoint {a b : D.OnSide i}
    {x : (D.part a.val).carrier} {y : (D.part b.val).carrier} {c : F i}
    (n : x ≠ 1) (e : MulAut.conj c ((D.inside a).map x) = (D.inside b).map y) :
    a = b ∧ c ∈ (D.inside a).map.range := by
  have t := congrArg (of (M := F)) e
  rw [of_move,← (D.inside a).eq,← (D.inside b).eq] at t
  have l : MulAut.conj ((D.inside b).byElt⁻¹ * (of c * (D.inside a).byElt))
      ((D.part a.val).incl x) = (D.part b.val).incl y := by
    rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,t,map_inv,MulAut.inv_apply,
      MulEquiv.symm_apply_apply]
  obtain ⟨k,u⟩ := D.disjoint n l
  obtain rfl := Subtype.ext k
  obtain ⟨w,h⟩ := u
  refine ⟨rfl,w,of_injective (M := F) i ?_⟩
  rw [← (D.inside a).eq,h,MulAut.conj_apply,mul_inv_cancel_left,mul_inv_cancel_right]

theorem on_side {a : α} {f : A →* F i} (v : Function.Injective f) (n : Nontrivial A)
    (p : Inclusion ((of (M := F)).comp f) (D.part a).incl) :
    Nonempty (Inclusion (D.part a).incl (of (M := F) (i := i))) := by
  obtain ⟨j,c,t⟩ := (D.part a).fixed (D.part a).incl (D.part a).inj
  obtain ⟨q⟩ := Inclusion.exists_of_range (f := (D.part a).incl) (of_injective j) c (by
    intro x
    obtain ⟨y,e⟩ := t x
    exact ⟨y,e.symm⟩)
  obtain ⟨x,h⟩ := exists_ne (1 : A)
  have l := Reduced.separate (F := F) (i := i) (j := j) (b := q.map (p.map x))
    (x := (p.trans q).byElt) ((map_ne_one_iff _ v).mpr h) ((p.trans q).eq x)
  subst j
  exact ⟨q⟩

theorem side_contains {A : Type} [Group A] (f : A →* F i)
    (v : Function.Injective f) (n : Nontrivial A) (s : FixesFactor A) :
    ∃ a : D.OnSide i, Nonempty (Inclusion f (D.inside a).map) := by
  obtain ⟨a,⟨p⟩⟩ := D.contains (of.comp f) ((of_injective i).comp v) n s
  let b : D.OnSide i := ⟨a,D.on_side v n p⟩
  let q := D.inside b
  let r : Inclusion ((of (M := F)).comp f) ((of (M := F)).comp q.map) :=
    ⟨p.map,q.byElt*p.byElt,(p.trans q).eq⟩
  obtain ⟨x,h⟩ := exists_ne (1 : A)
  obtain ⟨w,e⟩ := isolated (F := F) (x := r.byElt) (b := q.map (p.map x))
    ((map_ne_one_iff _ v).mpr h) (r.eq x)
  exact ⟨b,r.through (of_injective i) ⟨w,e.symm⟩⟩

def side (i : Bool) : Family (F i) (D.OnSide i) where
  part := D.sideFactor
  disjoint := by
    intro a b x y c n h
    exact D.side_disjoint (a := a) (b := b) (x := x) (y := y) (c := c) n h
  contains := fun f v n s => D.side_contains f v n s

end Family

end Jones.Arborescent.Pillow.Geometry.Reduced
