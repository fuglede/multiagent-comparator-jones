import Proofs.ConwaySignature
import Proofs.ConwayExpression

/-!
Arbitrary integral columns at a unit cut. The words realizing the
rational caps also rechart the two exteriors for the even fillings.
The topological filling and surgery inputs are exposed in Data.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Splice
open Band TwoFillings

inductive Chart : C → C → Prop
  | start {x} : Chart x x
  | turn {x y} : Chart (S x) y → Chart x y
  | down {x y} : Chart (D x) y → Chart x y
  | back {x y} : Chart (B x) y → Chart x y

variable {x y z : C} {a b : V} {d : Expr}

theorem Chart.preserves (h : Chart x y) : f x = f y := by
  induction h with
  | start => rfl
  | turn _ i => exact (f_rotate _).symm.trans i
  | down _ i => exact (f_D _).symm.trans i
  | back _ i => exact (f_B _).symm.trans i

theorem undo (u : d.box) (m : Matches x d.col) :
    ∃ z, Chart x z ∧ z.a.c = 1 ∧ z.b.c = 0 := by
  induction d generalizing x with
  | sum _ _ _ _ => exact False.elim u
  | flat => exact ⟨_,.start,m⟩
  | turn d i =>
    have t : Matches (S (S (S x))) d.col := by
      simp only [Matches,Expr.col,S,rotate,neg] at m ⊢; grind
    obtain ⟨w,j,l⟩ := i u t
    exact ⟨w,.turn (.turn (.turn j)),l⟩
  | down d i =>
    have t : Matches (B x) d.col := by
      simp only [Matches,Expr.col,D,twist,B,Exceptional.inverseTwist,neg,mul,add] at m ⊢; grind
    obtain ⟨w,j,l⟩ := i u t
    exact ⟨w,.back j,l⟩
  | back d i =>
    have t : Matches (D x) d.col := by
      simp only [Matches,Expr.col,D,twist,B,Exceptional.inverseTwist,neg,mul,add] at m ⊢; grind
    obtain ⟨w,j,l⟩ := i u t
    exact ⟨w,.down j,l⟩

theorem match_box (i : At x a) (j : At y b) (h : Det x y) :
    ∃ e : Expr, e.box ∧ e.vec = a ∧ Matches x e.col := by
  obtain ⟨e,g,v⟩ := realize a b ((i.unit j).mp h)
  have f := e.atVec
  rw [v] at f
  exact ⟨e,g,v,i.1.trans f.1.symm,i.2.trans f.2.symm⟩

/-- Two Seifert pairings before symmetrization. A single band
contributes the product of the traversal counts to the change of
linking. Perfectness is integral unimodularity in dual form.
The last three equations use Mullins and Casson surgery. -/
structure Data (x : C) (alex gamma : Rat) where
  n : Nat
  A : Form (Fin n)
  B : Form (Fin n)
  p : Band.Lattice (Fin n) → Int
  s : Int
  linear : Bilinear A
  passages : Functional p
  twist : ∀ u v, B u v = A u v + s*p u*p v
  perfect₀ : Perfect (symmetrize A)
  perfect₂ : Perfect (symmetrize B)
  offset : Rat
  W₀ : Rat
  W₂ : Rat
  mullins₀ : 12*W₀ = 3*signature (symmetrize A) - 2*(offset + slope x 0)
  mullins₂ : 12*W₂ = 3*signature (symmetrize B) - 2*(offset + slope x 2)
  surgery : 12*(W₂-W₀) = gamma*alex

noncomputable def Data.input {m g : Rat} (h : Data x m g) : Input (Fin h.n) x m g :=
  ⟨symmetrize h.A,symmetrize h.B,h.p,h.s,sym_even h.linear,changed h.twist,
    h.perfect₀ _ h.passages,h.perfect₂ _ h.passages,signature,fun _ _ => invariant,
    h.offset,h.W₀,h.W₂,h.mullins₀,h.mullins₂,h.surgery⟩

theorem index_of_chart {m g : Rat} (e : Chart x z) (u : z.a.c = 1) (v : z.b.c = 0)
    (t : Data z m g) (cal : Data Exceptional.base (LMO.fromFox 2 3) g) :
    f x+1 = 24*m := by
  have := TwoFillings.index t.input cal.input u v
  rw [e.preserves]; grind

/-- The caps and charts are obtained before the topological data
are requested. This allows unnormalized columns, either sign of
the determinant, and no arborescent hypothesis on either side. -/
theorem arbitrary (i : At x a) (j : At y b) (h : Det x y) :
    ∃ u v : Expr, u.box ∧ v.box ∧ u.vec = a ∧ v.vec = b ∧
    ∃ X Y, Chart x X ∧ Chart y Y ∧ X.a.c = 1 ∧ X.b.c = 0 ∧ Y.a.c = 1 ∧ Y.b.c = 0 ∧
    ∀ (m n g L R : Rat), Data X m g → Data Y n g →
      Data Exceptional.base (LMO.fromFox 2 3) g →
      K x y - K x v.col - K u.col y = 288*m*n ∧
      K x y - 288*LMO.Tensor.spliceL L R m n =
        (K x v.col - 288*L) + (K u.col y - 288*R) := by
  obtain ⟨u,r,c,p⟩ := match_box i j h
  obtain ⟨v,s,d,q⟩ := match_box j i h.symm
  obtain ⟨X,P,A,B'⟩ := undo r p
  obtain ⟨Y,Q,E,F⟩ := undo s q
  refine ⟨u,v,r,s,c,d,X,Y,P,Q,A,B',E,F,?_⟩
  intro m n g L R U W cal
  have T := Raw.cut p q (Expr.rational r) (Expr.rational s) h
  rw [index_of_chart P A B' U cal,index_of_chart Q E F W cal] at T
  rw [(LMO.Tensor.splice L R m n).1]
  grind

end Splice

end Jones.Arborescent.Raw
