import ArborescentTopology.FixedFactor

/-!
# A shared peripheral element fixes both pieces in the same factor
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

variable {G A B : Type} [Group G] [Group A] [Group B]

theorem shared_factor (s : FixesFactor A ∨ IsMulCommutative A)
    {f : A →* CoprodI F} (h : Function.Injective f) {c : CoprodI F} {a : A}
    (n : f a ≠ 1) (p : InFactor i c (f a)) (b : A) : InFactor i c (f b) := by
  rcases s with s|s
  · obtain ⟨j,d,q⟩ := s f h
    exact common_image n p (q a) (q b)
  obtain ⟨w,u⟩ := p
  have t := ((show Commute a b from isMulCommutative_iff.mp s a b).map f).map (MulAut.conj c)
  rw [u] at t
  exact central_letter (by
    intro e
    rw [e,map_one] at u
    exact n ((map_eq_one_iff _ (MulAut.conj c).injective).mp u)) t

theorem lattice_factor (u : Commute x y) (d : ¬ Dependent x y) :
    ∃ i c, InFactor i c x := by
  have n : x ≠ 1 := by
    rintro rfl
    exact d (finite_dependent IsOfFinOrder.one y)
  obtain ⟨c,⟨i,a,_,p⟩|⟨i,j,e,r⟩⟩ := reduce n
  · exact ⟨i,c,a,p⟩
  have h := r.dependent e (u.map (MulAut.conj c))
  exact (d ((dependent_iff (MulAut.conj c).toMonoidHom (MulAut.conj c).injective).mp h)).elim

theorem FixesFactor.seam (s : FixesFactor A ∨ IsMulCommutative A)
    (t : FixesFactor B ∨ IsMulCommutative B) {l : A →* G} {r : B →* G}
    (u : Function.Injective l) (v : Function.Injective r)
    {a : A} {b : B} {w h : G} (p : l a = w) (q : r b = w)
    (m : Commute w h) (d : ¬ Dependent w h)
    (g : ∀ H : Subgroup G, l.range ≤ H → r.range ≤ H → ∀ z, z ∈ H) : FixesFactor G := by
  intro F inst f j
  have k := mt (dependent_iff f j).mp d
  obtain ⟨i,c,o⟩ := lattice_factor (m.map f) k
  have n : f w ≠ 1 := by
    intro e
    apply k
    rw [e]
    exact finite_dependent IsOfFinOrder.one _
  let H := (of (M := F) (i := i)).range.comap ((MulAut.conj c).toMonoidHom.comp f)
  have L : l.range ≤ H := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨b,e⟩ := shared_factor s (f := f.comp l) (j.comp u)
      (a := a) (by rwa [MonoidHom.comp_apply,p]) (i := i) (c := c)
      (by rwa [MonoidHom.comp_apply,p]) z
    exact ⟨b,e.symm⟩
  have R : r.range ≤ H := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨b,e⟩ := shared_factor t (f := f.comp r) (j.comp v)
      (a := b) (by rwa [MonoidHom.comp_apply,q]) (i := i) (c := c)
      (by rwa [MonoidHom.comp_apply,q]) z
    exact ⟨b,e.symm⟩
  refine ⟨i,c,fun z => ?_⟩
  obtain ⟨b,e⟩ := g H L R z
  exact ⟨b,e.symm⟩

end Jones.Arborescent.Pillow.Geometry.Reduced
