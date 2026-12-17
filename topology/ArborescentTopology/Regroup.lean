import ArborescentTopology.BallCounts

/-!
# Regrouping four free factors via the universal property
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Monoid

variable {A B C D G H W X Y : Type}
    [Group A] [Group B] [Group C] [Group D] [Group G] [Group H] [Group W] [Group X] [Group Y]

namespace FreeJoin

def letters (A B : Type) [Group A] [Group B] : FreeJoin A B (CoprodI (pairGroup A B)) where
  left := CoprodI.of (M := pairGroup A B) (i := false)
  right := CoprodI.of (M := pairGroup A B) (i := true)
  generate := by
    intro S a b x
    induction x using CoprodI.induction_on with
    | one => exact S.one_mem
    | of i x =>
      cases i
      · exact a ⟨x,rfl⟩
      exact b ⟨x,rfl⟩
    | mul _ _ u v => exact S.mul_mem u v
  extend := by
    intro T _ f g
    let h : ∀ i, pairGroup A B i →* T := fun
      | false => f
      | true => g
    exact ⟨CoprodI.lift h,fun x => CoprodI.lift_of h (i := false) x,
      fun y => CoprodI.lift_of h (i := true) y⟩

def trivialLeft (h : Subsingleton A) (e : B ≃* G) : FreeJoin A B G where
  left := 1
  right := e.toMonoidHom
  generate := fun _ _ b x => b (e.surjective x)
  extend := by
    intro T _ f g
    refine ⟨g.comp e.symm.toMonoidHom,fun x => ?_,fun y => ?_⟩
    · simp [h.elim x 1]
    simp

def flip (J : FreeJoin A B G) : FreeJoin B A G where
  left := J.right
  right := J.left
  generate := fun S b a => J.generate S a b
  extend := by
    intro T _ g f
    obtain ⟨p,h,t⟩ := J.extend f g
    exact ⟨p,t,h⟩

theorem in_subgroup (J : FreeJoin A B G) (f : G →* H) (S : Subgroup H)
    (l : ∀ x, f (J.left x) ∈ S) (r : ∀ y, f (J.right y) ∈ S) (z : G) : f z ∈ S :=
  J.generate (S.comap f) (by rintro _ ⟨x,rfl⟩;exact l x) (by rintro _ ⟨y,rfl⟩;exact r y) z

/-- Regroup the four indexed factors. All five supplied decompositions
may use unrelated models of the corresponding free products. -/
theorem interchange (J : FreeJoin X Y W) (p : FreeJoin A B X) (q : FreeJoin C D Y)
    (u : FreeJoin A C G) (v : FreeJoin B D H) : Nonempty (FreeJoin G H W) := by
  obtain ⟨f,a,b⟩ := u.extend (J.left.comp p.left) (J.right.comp q.left)
  obtain ⟨g,c,d⟩ := v.extend (J.left.comp p.right) (J.right.comp q.right)
  refine ⟨f,g,?_,?_⟩
  · intro S l r x
    apply J.generate S _ _ x
    · rintro _ ⟨z,rfl⟩
      exact p.in_subgroup J.left S (fun x => l ⟨_,a x⟩) (fun y => r ⟨_,c y⟩) z
    rintro _ ⟨z,rfl⟩
    exact q.in_subgroup J.right S (fun x => l ⟨_,b x⟩) (fun y => r ⟨_,d y⟩) z
  intro T _ F G
  obtain ⟨m,e,h⟩ := p.extend (F.comp u.left) (G.comp v.left)
  obtain ⟨n,k,t⟩ := q.extend (F.comp u.right) (G.comp v.right)
  obtain ⟨s,o,w⟩ := J.extend m n
  have P : s.comp f = F := by
    refine u.ext (fun x => ?_) (fun x => ?_)
    · rw [MonoidHom.comp_apply,a,MonoidHom.comp_apply,o]
      exact e x
    rw [MonoidHom.comp_apply,b,MonoidHom.comp_apply,w]
    exact k x
  have Q : s.comp g = G := by
    refine v.ext (fun x => ?_) (fun x => ?_)
    · rw [MonoidHom.comp_apply,c,MonoidHom.comp_apply,o]
      exact h x
    rw [MonoidHom.comp_apply,d,MonoidHom.comp_apply,w]
    exact t x
  exact ⟨s,DFunLike.congr_fun P,DFunLike.congr_fun Q⟩

end FreeJoin

end Jones.Arborescent.Pillow.Geometry.Holonomy
