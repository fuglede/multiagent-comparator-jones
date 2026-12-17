import ArborescentTopology.LabelRules

/-!
# Counting continuous binary labels on the components of a resolution
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

namespace Rule

variable {P Q : Rule X}

omit [TopologicalSpace X] in
theorem ext (d : P.dom = Q.dom) (h : ∀ f, P.allows f ↔ Q.allows f) : P = Q := by
  cases P
  cases Q
  cases d
  have e := funext fun x => propext (h x)
  cases e
  rfl

theorem plain_push {j : X → Y} (h : IsEmbedding j) :
    (plain A).push j = plain (j '' A) :=
  ext rfl (fun _ => h.isInducing.continuousOn_image_iff.symm)

theorem plain_joint (a : IsClosed A) (b : IsClosed B) :
    (plain A).joint (plain B) = plain (A ∪ B) :=
  ext rfl (fun _ => ⟨fun h => h.1.union_of_isClosed h.2 a b,
    fun h => ⟨h.mono subset_union_left,h.mono subset_union_right⟩⟩)

def Paint (P : Rule X) := {f : X → Bool // P.allows f ∧ ∀ x ∉ P.dom, f x = false}

omit [TopologicalSpace X] in
theorem paint (a : P.allows f) : ∃ x : P.Paint, EqOn x.val f P.dom := by
  let g x := if x ∈ P.dom then f x else false
  have b : EqOn g f P.dom := fun _ h => ite_eq_left h
  exact ⟨⟨g,P.congr a b.symm,fun _ h => ite_eq_right h⟩,b⟩

omit [TopologicalSpace X] in
theorem unique {x y : P.Paint} (a : EqOn x.val y.val P.dom) : x = y := by
  apply Subtype.ext
  funext u
  by_cases h : u ∈ P.dom
  · exact a h
  exact (x.prop.2 _ h).trans (y.prop.2 _ h).symm

omit [TopologicalSpace X] in
theorem Same.card (a : Same P Q S) : Nat.card P.Paint = Nat.card Q.Paint := by
  have l (x : P.Paint) : ∃ y : Q.Paint, EqOn y.val x.val S := by
    obtain ⟨g,b,c⟩ := a.toRight.extend x.val x.prop.1
    obtain ⟨y,e⟩ := paint b
    exact ⟨y,(e.mono a.right).trans c⟩
  choose F h using l
  suffices Function.Bijective F from Nat.card_congr (Equiv.ofBijective _ this)
  constructor
  · intro x y e
    apply unique
    apply a.toLeft.uniq x.prop.1 y.prop.1
    exact (h x).symm.trans (e.symm ▸ h y)
  intro y
  obtain ⟨g,b,c⟩ := a.toLeft.extend y.val y.prop.1
  obtain ⟨x,e⟩ := paint b
  exact ⟨x,unique (a.toRight.uniq (F x).prop.1 y.prop.1
    ((h x).trans ((e.mono a.left).trans c)))⟩

omit [TopologicalSpace X] in
theorem disjoint_card (a : Disjoint P.dom Q.dom) :
    Nat.card (P.joint Q).Paint = Nat.card P.Paint * Nat.card Q.Paint := by
  have l (x : P.Paint × Q.Paint) :
      ∃ y : (P.joint Q).Paint, EqOn y.val x.1.val P.dom ∧ EqOn y.val x.2.val Q.dom := by
    obtain ⟨f,b,c⟩ := paste (A := P.dom) (B := Q.dom) (f := x.1.val) (g := x.2.val)
      (fun _ h => (disjoint_left.mp a h.1 h.2).elim)
    obtain ⟨y,e⟩ := paint (P := P.joint Q) (f := f)
      ⟨P.congr x.1.prop.1 b.symm,Q.congr x.2.prop.1 c.symm⟩
    exact ⟨y,(e.mono subset_union_left).trans b,(e.mono subset_union_right).trans c⟩
  choose F b c using l
  suffices Function.Bijective F from (Nat.card_congr (Equiv.ofBijective _ this).symm).trans
    (Nat.card_prod _ _)
  constructor
  · intro x y e
    exact Prod.ext (unique ((b x).symm.trans (e.symm ▸ b y)))
      (unique ((c x).symm.trans (e.symm ▸ c y)))
  intro z
  obtain ⟨x,d⟩ := paint (P := P) z.prop.1.1
  obtain ⟨y,e⟩ := paint (P := Q) z.prop.1.2
  exact ⟨(x,y),unique (((b _).trans d).union ((c _).trans e))⟩

theorem single (a : IsConnected A) : Nat.card (plain A).Paint = 2 := by
  obtain ⟨u,h⟩ := a.nonempty
  let F (z : (plain A).Paint) := z.val u
  suffices Function.Bijective F by
    rw [Nat.card_congr (Equiv.ofBijective _ this),Nat.card_eq_fintype_card,Fintype.card_bool]
  constructor
  · intro x y e
    exact unique (fun _ v => (a.isPreconnected.constant x.prop.1 v h).trans
      (e.trans (a.isPreconnected.constant y.prop.1 h v)))
  intro b
  obtain ⟨z,p⟩ := paint (P := plain A) (f := fun _ => b) continuousOn_const
  exact ⟨z,p h⟩

theorem count [T2Space X] {m : ℕ} (a : Resolution.Partition A m) :
    Nat.card (plain A).Paint = 2^m := by
  induction a with
  | empty =>
    have : Unique (plain (∅ : Set X)).Paint :=
      ⟨⟨⟨fun _ => false,continuousOn_const,fun _ _ => rfl⟩⟩,fun _ => unique (fun _ e => e.elim)⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩,pow_zero]
  | add h p d ih =>
    rw [← plain_joint h.compact.isClosed p.compact.isClosed,disjoint_card d,ih,
      single p.connected,pow_succ]

end Rule

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
