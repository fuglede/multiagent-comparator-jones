import ArborescentTopology.HandRecursion

/-!
# Representations of an annular sum with specified meridian image
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

open Direct Holonomy Periods Branched Raw Raw.Examples Patch
attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {A B : Set Ball}
    {C : TangleCover X A} {D : TangleCover Y B} {s : A5}

theorem annular_choices (p : LocalExtension X) (q : LocalExtension Y)
    (C : TangleCover X A) (D : TangleCover Y B) (s : A5) :
    let U := horizontal_sum C D
    ∃ e : Fix (around U false) s ≃ Fix (around C true) s × Fix (around D false) s,
      (∀ a, Long (across U false) a =
        Long (across D false) (e a).2 * Long (across C true) (e a).1) ∧
      (∀ a, (e a).1.val = 1 → (e a).2.val = 1 → a.val = 1) := by
  let U := horizontal_sum C D
  obtain ⟨l,r,v,h⟩ := annular_data p q C D
  let f (a : Fix (around U false) s) : Fix (around C true) s × Fix (around D false) s :=
    (⟨a.val.comp (annLeft C D),by rw [MonoidHom.comp_apply,l,a.prop]⟩,
     ⟨a.val.comp (annRight C D),by rw [MonoidHom.comp_apply,r,a.prop]⟩)
  have ext (a b : AtPort U false →* A5)
      (x : a.comp (annLeft C D) = b.comp (annLeft C D))
      (y : a.comp (annRight C D) = b.comp (annRight C D)) : a = b :=
    MonoidHom.ext (h (a.eqLocus b) (by rintro _ ⟨i,rfl⟩;exact DFunLike.congr_fun x i)
      (by rintro _ ⟨i,rfl⟩;exact DFunLike.congr_fun y i))
  have b : Function.Bijective f := by
    constructor
    · intro a b t
      exact Subtype.ext (ext _ _ (congrArg (fun z => z.1.val) t) (congrArg (fun z => z.2.val) t))
    rintro ⟨a,b⟩
    obtain ⟨c,m,n⟩ := annular_lift p q a.val b.val (a.prop.trans b.prop.symm)
    have j : c (around U false) = s := by rw [← l,m,a.prop]
    exact ⟨⟨c,j⟩,Prod.ext (Subtype.ext (MonoidHom.ext m)) (Subtype.ext (MonoidHom.ext n))⟩
  refine ⟨Equiv.ofBijective f b,?_,fun a x y => ext _ _ x y⟩
  intro a
  exact (congrArg a.val v).trans (map_mul a.val _ _)

abbrev Extensions (x : Expr) (i : Bool) (s : A5) := Fix (north x i) s

def TraceCounts (x : Expr) (i : Bool) (F : Scores) :=
  (∀ a : Extensions x i 1, a.val = 1) ∧
    ∀ s, Full s → Finite (Extensions x i s) ∧ score (Long (east x i) (m := north x i) (a := s)) s = F

theorem single_trace (b i : Bool) :
    TraceCounts (hand b) i (step (Extremal.handSign b) delta) := by
  obtain ⟨_,_,k⟩ := hand_basis b i
  exact ⟨hand_one k,fun _ a => ⟨hand_finite k _,single_score a k⟩⟩

theorem add_trace {x : Expr} {F : Scores} (b : Bool) (h : Primitive x.vec)
    (a : TraceCounts x false F) :
    TraceCounts ((hand b).sum x) false (step (Extremal.handSign b) F) := by
  have t := (profile (left_data (Examples.single b)).1).2
  have v := (profile h).2
  have E := annular_choices t v (piece (hand b)).cover (piece x).cover
  obtain ⟨_,_,k⟩ := hand_basis b true
  constructor
  · intro l
    obtain ⟨e,_,w⟩ := E 1
    exact w _ (hand_one k (e l).1) (a.1 (e l).2)
  intro s j
  obtain ⟨e,m,_⟩ := E s
  obtain ⟨u,h⟩ := a.2 s j
  have := hand_finite k s
  refine ⟨Finite.of_equiv _ e.symm,?_⟩
  rw [← h,← combine_score j k]
  exact score_congr e m

end Jones.Arborescent.Pillow.Geometry.FiveLetter
