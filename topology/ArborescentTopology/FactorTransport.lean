import ArborescentTopology.FactorFamily

/-!
# Factor families of the trivial group, one fixed group and isomorphic groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

variable {A B C G H α β : Type} [Group A] [Group B] [Group C] [Group G] [Group H]

def Factor.map (p : Factor G) {f : G →* H} (v : Function.Injective f) : Factor H :=
  ⟨p.carrier,p.fixed,f.comp p.incl,v.comp p.inj⟩

def Family.empty (h : Subsingleton G) : Family G Empty where
  part := Empty.elim
  disjoint := by intro i;cases i
  contains := by
    intro A _ f k n _
    exact (not_subsingleton_iff_nontrivial.mpr n (Function.Injective.subsingleton k)).elim

def Family.single (n : Nontrivial G) (h : FixesFactor G) : Family G Unit where
  part := fun _ => ⟨G,h,MonoidHom.id _,Function.injective_id⟩
  disjoint := by
    intro i j x y c _ _
    exact ⟨Subsingleton.elim _ _,c,rfl⟩
  contains := by
    intro A _ f _ _ _
    exact ⟨(),⟨f,1,fun x => by rw [map_one,MulAut.one_apply];rfl⟩⟩

def Family.move (D : Family G α) (e : G ≃* H) : Family H α where
  part := fun i => (D.part i).map (f := e.toMonoidHom) e.injective
  disjoint := by
    intro i j x y c n h
    obtain ⟨b,rfl⟩ := e.surjective c
    have d : MulAut.conj b ((D.part i).incl x) = (D.part j).incl y := by
      apply e.injective
      rw [show e (MulAut.conj b _) = _ from conjugate_map e.toMonoidHom _ _]
      exact h
    obtain ⟨rfl,a,l⟩ := D.disjoint n d
    exact ⟨rfl,a,congrArg e l⟩
  contains := by
    intro A _ f k n h
    obtain ⟨i,⟨p⟩⟩ := D.contains (e.symm.toMonoidHom.comp f) (e.symm.injective.comp k) n h
    refine ⟨i,⟨p.map,e p.byElt,fun x => ?_⟩⟩
    have t := congrArg e.toMonoidHom (p.eq x)
    rw [conjugate_map] at t
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply] at t
    exact t

theorem Family.invariant (D : Family G α) (E : Family H β) (e : G ≃* H) :
    ∃ b : α ≃ β, ∀ i, Nonempty ((D.part i).carrier ≃* (E.part (b i)).carrier) :=
  (D.move e).compare E

end Jones.Arborescent.Pillow.Geometry.Reduced
