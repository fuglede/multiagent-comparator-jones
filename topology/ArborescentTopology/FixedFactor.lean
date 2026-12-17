import ArborescentTopology.CommonImage

/-!
# Groups whose injections into free products land in a conjugate of one factor
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

variable {G A B : Type} [Group G] [Group A] [Group B]

def FixesFactor (G : Type) [Group G] : Prop :=
  ∀ {F : Bool → Type} [∀ i, Group (F i)] (f : G →* CoprodI F),
    Function.Injective f → ∃ i c, ∀ g, InFactor i c (f g)

theorem FixesFactor.of_center {a b z : G} (n : z ≠ 1)
    (u : ∀ x, Commute z x) (t : ¬ Commute a b) : FixesFactor G := by
  intro F inst f h
  obtain ⟨c,p⟩ := reduce ((map_ne_one_iff _ h).mpr n)
  let e := (MulAut.conj c).toMonoidHom.comp f
  have v (g) := (u g).map e
  rcases p with ⟨i,w,l,r⟩|⟨i,j,k,r⟩
  · refine ⟨i,c,fun g => ?_⟩
    have d := v g
    rw [show e z = of w from r] at d
    exact central_letter l d
  exact (t (Commute.of_map ((MulAut.conj c).injective.comp h) (r.abelian k (v a) (v b)))).elim

theorem FixesFactor.join (s : FixesFactor A) (t : FixesFactor B)
    {l : A →* G} {r : B →* G} (u : Function.Injective l) (v : Function.Injective r)
    {x : A} {y : B} (m : x ≠ 1) (e : l x = r y)
    (g : ∀ H : Subgroup G, l.range ≤ H → r.range ≤ H → ∀ p, p ∈ H) : FixesFactor G := by
  intro F inst f h
  obtain ⟨i,c,p⟩ := s (f.comp l) (h.comp u)
  obtain ⟨j,d,q⟩ := t (f.comp r) (h.comp v)
  have n : f (l x) ≠ 1 := (map_ne_one_iff _ h).mpr ((map_ne_one_iff _ u).mpr m)
  have w : InFactor j d (f (l x)) := by rw [e];exact q y
  let H := (of (M := F) (i := i)).range.comap ((MulAut.conj c).toMonoidHom.comp f)
  refine ⟨i,c,fun a => ?_⟩
  have l' : l.range ≤ H := by
    rintro _ ⟨b,rfl⟩
    obtain ⟨z,k⟩ := p b
    exact ⟨z,k.symm⟩
  have r' : r.range ≤ H := by
    rintro _ ⟨b,rfl⟩
    obtain ⟨z,k⟩ := common_image n (p x) w (q b)
    exact ⟨z,k.symm⟩
  obtain ⟨z,k⟩ := g H l' r' a
  exact ⟨z,k.symm⟩

theorem FixesFactor.equiv (s : FixesFactor A) (e : A ≃* G) : FixesFactor G := by
  intro F inst f h
  obtain ⟨i,c,p⟩ := s (f.comp e.toMonoidHom) (h.comp e.injective)
  refine ⟨i,c,fun g => ?_⟩
  obtain ⟨a,rfl⟩ := e.surjective g
  exact p a

theorem FixesFactor.indecomposable (s : FixesFactor G) (J : Holonomy.FreeJoin A B G) :
    Subsingleton A ∨ Subsingleton B := by
  obtain ⟨e⟩ := J.equivalence
  obtain ⟨i,c,p⟩ := s e.toMonoidHom e.injective
  have q : ∀ u, InFactor i c u := by
    intro u
    obtain ⟨a,rfl⟩ := e.surjective u
    exact p a
  cases i
  · exact .inr (full_factor q (j := true) (by decide))
  exact .inl (full_factor q (j := false) (by decide))

end Jones.Arborescent.Pillow.Geometry.Reduced
