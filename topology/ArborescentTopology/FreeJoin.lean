import ArborescentTopology.RestrictedFrame

/-!
# Universal property of the two-factor free product and representation counts
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Monoid Reduced

variable {A B G H : Type} [Group A] [Group B] [Group G] [Group H]

structure FreeJoin (A B G : Type) [Group A] [Group B] [Group G] where
  left : A →* G
  right : B →* G
  generate : ∀ S : Subgroup G, left.range ≤ S → right.range ≤ S → ∀ g, g ∈ S
  extend : ∀ {H : Type} [Group H] (a : A →* H) (b : B →* H),
    ∃ c : G →* H, (∀ x, c (left x) = a x) ∧ (∀ y, c (right y) = b y)

namespace FreeJoin

variable (J : FreeJoin A B G)

include J in
theorem ext {p q : G →* H} (a : ∀ x, p (J.left x) = q (J.left x))
    (b : ∀ y, p (J.right y) = q (J.right y)) : p = q := by
  apply MonoidHom.ext
  exact J.generate (p.eqLocus q) (by rintro _ ⟨x,rfl⟩;exact a x)
    (by rintro _ ⟨y,rfl⟩;exact b y)

def homEquiv (H : Type) [Group H] : (G →* H) ≃ (A →* H) × (B →* H) :=
  Equiv.ofBijective (fun p => (p.comp J.left,p.comp J.right)) (by
    constructor
    · intro p q e
      exact J.ext (fun x => DFunLike.congr_fun (congrArg Prod.fst e) x)
        (fun y => DFunLike.congr_fun (congrArg Prod.snd e) y)
    rintro ⟨a,b⟩
    obtain ⟨c,l,r⟩ := J.extend a b
    exact ⟨c,Prod.ext (MonoidHom.ext l) (MonoidHom.ext r)⟩)

include J in
theorem count (H : Type) [Group H] :
    Nat.card (G →* H) = Nat.card (A →* H) * Nat.card (B →* H) :=
  (Nat.card_congr (J.homEquiv H)).trans (Nat.card_prod _ _)

include J in
theorem equivalence : Nonempty (G ≃* CoprodI (pairGroup A B)) := by
  let l : A →* CoprodI (pairGroup A B) := CoprodI.of (M := pairGroup A B) (i := false)
  let r : B →* CoprodI (pairGroup A B) := CoprodI.of (M := pairGroup A B) (i := true)
  let u : ∀ i, pairGroup A B i →* G := fun
    | false => J.left
    | true => J.right
  let g := CoprodI.lift u
  obtain ⟨f,s,t⟩ := J.extend l r
  have a : g.comp f = MonoidHom.id G := by
    refine J.ext (fun x => ?_) (fun x => ?_)
    · rw [MonoidHom.comp_apply,s]
      exact CoprodI.lift_of u (i := false) x
    rw [MonoidHom.comp_apply,t]
    exact CoprodI.lift_of u (i := true) x
  have b : f.comp g = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro x
    change f (g x) = x
    induction x using CoprodI.induction_on with
    | one => rw [map_one,map_one]
    | of i x =>
      rw [show g (CoprodI.of x) = u i x from CoprodI.lift_of _ _]
      cases i
      · exact s x
      exact t x
    | mul x y p q => rw [map_mul,map_mul,p,q]
  exact ⟨MonoidHom.toMulEquiv f g a b⟩

theorem injective : Function.Injective J.left ∧ Function.Injective J.right := by
  obtain ⟨f,l,_⟩ := J.extend (MonoidHom.id _) 1
  obtain ⟨g,_,r⟩ := J.extend 1 (MonoidHom.id _)
  exact ⟨Function.LeftInverse.injective (g := f) l,Function.LeftInverse.injective (g := g) r⟩

include J in
theorem restrictions : Restrictions G ↔ Restrictions A ∧ Restrictions B := by
  constructor
  · intro h
    exact ⟨h.sub _ J.injective.1,h.sub _ J.injective.2⟩
  rintro ⟨a,b⟩
  obtain ⟨e⟩ := J.equivalence
  have d : ∀ i, Restrictions (pairGroup A B i) := by
    rintro (_|_)
    · exact a
    exact b
  exact (free_restrictions d).sub e.toMonoidHom e.injective

end FreeJoin

end Jones.Arborescent.Pillow.Geometry.Holonomy
