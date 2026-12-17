import ArborescentTopology.PrimeCriterion

/-!
# Inclusions of marked subgroups up to conjugacy
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

variable {A B C G H : Type} [Group A] [Group B] [Group C] [Group G] [Group H]
    {f : A →* G} {g : B →* G} {h : C →* G}

theorem conjugate_map (f : A →* G) (a b : A) :
    f (MulAut.conj a b) = MulAut.conj (f a) (f b) := by
  rw [MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]

structure Inclusion (f : A →* G) (g : B →* G) where
  map : A →* B
  byElt : G
  eq : ∀ a, MulAut.conj byElt (f a) = g (map a)

theorem Inclusion.exists_of_range (u : Function.Injective g) (c : G)
    (k : ∀ a, MulAut.conj c (f a) ∈ g.range) : Nonempty (Inclusion f g) := by
  let j := MonoidHom.ofInjective u
  let φ := ((MulAut.conj c).toMonoidHom.comp f).codRestrict g.range k
  refine ⟨j.symm.toMonoidHom.comp φ,c,fun a => ?_⟩
  exact congrArg Subtype.val (j.apply_symm_apply (φ a)).symm

theorem Inclusion.injective (i : Inclusion f g) (u : Function.Injective f) :
    Function.Injective i.map := by
  intro x y e
  apply u
  apply (MulAut.conj i.byElt).injective
  rw [i.eq,i.eq,e]

def Inclusion.trans (i : Inclusion f g) (j : Inclusion g h) : Inclusion f h where
  map := j.map.comp i.map
  byElt := j.byElt*i.byElt
  eq a := by rw [map_mul,MulAut.mul_apply,i.eq,j.eq];rfl

def Inclusion.post (i : Inclusion f g) (j : G →* H) :
    Inclusion (j.comp f) (j.comp g) where
  map := i.map
  byElt := j i.byElt
  eq a := by rw [MonoidHom.comp_apply,← conjugate_map,i.eq];rfl

theorem Inclusion.through {k : G →* H} (i : Inclusion (k.comp f) (k.comp g))
    (v : Function.Injective k) (p : i.byElt ∈ k.range) : Nonempty (Inclusion f g) := by
  obtain ⟨a,e⟩ := p
  refine ⟨i.map,a,fun x => v ?_⟩
  rw [conjugate_map,e]
  exact i.eq x

theorem Inclusion.onto (i : Inclusion f f) (v : Function.Injective f)
    (p : i.byElt ∈ f.range) : Function.Surjective i.map := by
  obtain ⟨a,e⟩ := p
  intro x
  refine ⟨(MulAut.conj a).symm x,v ?_⟩
  rw [← i.eq,← e,← conjugate_map,MulEquiv.apply_symm_apply]

end Jones.Arborescent.Pillow.Geometry.Reduced
