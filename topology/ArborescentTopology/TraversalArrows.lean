import ArborescentTopology.DrawingClosure

/-!
# The traversal direction at the endpoints of arcs on the knot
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

open Diagram

variable {i j : Bool} {V W Z : Set Ball} {d e : Diagram}

attribute [local irreducible] Ball.pt wedge slice SumBall.embed Three.round

open LocalCrossing

variable {K L M : Set RoundThree} {u : Angle ≃ₜ K} {x y : RoundThree}
variable {a b : Ball → RoundThree}

def Enters (u : Angle ≃ₜ K) (L : Set RoundThree) (x : RoundThree) (b : Bool) :=
  ∃ (z : Angle) (r : ℝ), (u z).val = x ∧ 0 < r ∧
    ∀ t ∈ Ioo (0:ℝ) r, (u (z + phase (if b then t else -t))).val ∈ L

theorem Enters.mono (h : Enters u L x i) (k : L ⊆ M) : Enters u M x i := by
  obtain ⟨z,r,v,d,p⟩ := h
  exact ⟨z,r,v,d,fun t a => k (p t a)⟩

theorem Enters.opposite (h : Enters u L x i) (w : Enters u M x j)
    (k : (L ∩ M).Finite) : j = !i := by
  by_contra v
  have e : j = i := by cases i <;> cases j <;> first | rfl | contradiction
  subst j
  obtain ⟨z,r,a,d,p⟩ := h
  obtain ⟨q,s,b,f,t⟩ := w
  have j := u.injective (Subtype.ext (b.trans a.symm))
  subst q
  let m := min (min r s) 1
  let F (t : ℝ) := (u (z + phase (if i then t else -t))).val
  have c : InjOn F (Ioo 0 m) := by
    rintro g ⟨l,h⟩ y ⟨l',h'⟩ eq
    have d := add_left_cancel (u.injective (Subtype.ext eq))
    obtain ⟨a,k⟩ := phase_iff.mp d
    have hg := (lt_min_iff.mp h).2
    have hy := (lt_min_iff.mp h').2
    rcases lt_trichotomy a 0 with j|j|j
    · have h : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
      cases i <;> simp only [Bool.false_eq_true,ite_true,ite_false] at k <;> linarith
    · rw [j,Int.cast_zero,mul_zero,add_zero] at k
      cases i <;> simpa using k
    have h : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    cases i <;> simp only [Bool.false_eq_true,ite_true,ite_false] at k <;> linarith
  apply (Ioo_infinite (show (0:ℝ) < m by exact lt_min (lt_min d f) zero_lt_one)).image c
  apply k.subset
  rintro _ ⟨y,⟨l,r⟩,rfl⟩
  have a := lt_min_iff.mp (lt_min_iff.mp r).1
  exact ⟨p _ ⟨l,a.1⟩,t _ ⟨l,a.2⟩⟩

theorem directed_pair {g : I → K} (h : Ordered u g)
    (w : ∀ t, (g t).val ∈ L) :
    Enters u L (g 0).val true ∧ Enters u L (g 1).val false := by
  obtain ⟨l,c,d,q⟩ := h
  have a : 0 < l 1 - l 0 := sub_pos.mpr (d zero_lt_one)
  have f (r) (k : r ∈ Icc (l 0) (l 1)) : (u (phase r)).val ∈ L := by
    obtain ⟨t,rfl⟩ := intermediate_value_univ _ _ c k
    rw [q]
    exact w t
  refine ⟨⟨_,_,congrArg Subtype.val (q 0),a,?_⟩,⟨_,_,congrArg Subtype.val (q 1),a,?_⟩⟩
  · rintro t ⟨v,j⟩
    exact f (l 0 + t) ⟨by linarith,by linarith⟩
  rintro t ⟨v,j⟩
  exact f (l 1 + -t) ⟨by linarith,by linarith⟩

theorem oriented_pair {g : I → K} (h : Ordered u (g ∘ LocalCrossing.orient i))
    (w : ∀ t, (g t).val ∈ L) :
    Enters u L (g 0).val i ∧ Enters u L (g 1).val (!i) := by
  have t := directed_pair h (fun x => w _)
  cases i
  · change Enters u L (g (σ 0)).val true ∧ Enters u L (g (σ 1)).val false at t
    rw [symm_zero,symm_one] at t
    exact t.symm
  exact t

theorem arc_arrows (h : Segment L x y) (m : L ⊆ K) (u : Angle ≃ₜ K) :
    ∃ b, Enters u L x b ∧ Enters u L y (!b) := by
  obtain ⟨g,i,rfl⟩ := h
  let f (z : I) : K := ⟨g z,m (mem_range_self _)⟩
  obtain ⟨b,t⟩ := order u (g.continuous.subtype_mk (fun z => m (mem_range_self _)))
    (fun x y e => i (congrArg Subtype.val e))
  have b' := oriented_pair (g := f) t (L := range g) (fun _ => mem_range_self _)
  change Enters u _ (g 0) b ∧ Enters u _ (g 1) (!b) at b'
  exact ⟨b,by rwa [g.source,g.target] at b'⟩

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
