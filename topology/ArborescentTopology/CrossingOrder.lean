import ArborescentTopology.Passes

/-!
# Ordering the two points in each fibre of a spherical projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison
attribute [local irreducible] Ball.pt hem

variable {K : Set RoundThree} {n : ℕ}

structure Crossings (K : Set RoundThree) (n : ℕ) where
  hi : Fin n → K
  lo : Fin n → K
  above : ∀ i, altitude (lo i).val < altitude (hi i).val
  disjoint : ∀ i j, hi i ≠ lo j
  distinct : Function.Injective hi
  same : ∀ i, view (hi i).val = view (lo i).val
  pair : ∀ x y : K, view x.val = view y.val → x = y ∨
    ∃ i, (x = hi i ∧ y = lo i) ∨ (x = lo i ∧ y = hi i)

theorem Projection.ordered (h : Projection K n) (p : doubles view K) :
    ∃ x y : K, view x.val = p.val ∧ view y.val = p.val ∧ altitude y.val < altitude x.val := by
  obtain ⟨x,a,y,b,d,u,v⟩ := p.prop
  have t := mt (coordinate_inj (h.poles x a) (h.poles y b) (u.trans v.symm)) d
  rcases lt_or_gt_of_ne t with w|w
  · exact ⟨⟨y,b⟩,⟨x,a⟩,v,u,w⟩
  exact ⟨⟨x,a⟩,⟨y,b⟩,u,v,w⟩

theorem Projection.list (h : Projection K n) : Nonempty (Crossings K n) := by
  have := (Set.finite_of_encard_eq_coe h.count).to_subtype
  let e : Fin n ≃ doubles view K := (Finite.equivFinOfCardEq
    (by rw [Nat.card_coe_set_eq,Set.ncard_def,h.count,ENat.toNat_natCast])).symm
  choose hi lo u v t using fun i => h.ordered (e i)
  have d (i) : hi i ≠ lo i := by
    intro m
    have r := t i
    rw [m] at r
    exact (lt_irrefl _ r)
  have f (i) (x : K) (m : view x.val = (e i).val) : x = hi i ∨ x = lo i := by
    rcases h.binary _ x.prop _ (hi i).prop _ (lo i).prop
        (m.trans (u i).symm) (m.trans (v i).symm) with a|a|a
    · exact .inl (Subtype.ext a)
    · exact .inr (Subtype.ext a)
    exact (d i (Subtype.ext a)).elim
  refine ⟨hi,lo,t,?_,?_,fun i => (u i).trans (v i).symm,?_⟩
  · intro i j m
    have a : i = j := e.injective (Subtype.ext ((u i).symm.trans (by rw [m];exact v j)))
    exact d i (by rwa [← a] at m)
  · intro i j m
    exact e.injective (Subtype.ext ((u i).symm.trans (by rw [m];exact u j)))
  intro x y w
  by_cases a : x = y
  · exact .inl a
  let p : doubles view K := ⟨view x.val,x.val,x.prop,y.val,y.prop,mt Subtype.ext a,rfl,w.symm⟩
  obtain ⟨i,r⟩ := e.surjective p
  have l : view x.val = (e i).val := congrArg Subtype.val r.symm
  refine .inr ⟨i,?_⟩
  rcases f i x l with z|z <;> rcases f i y (w.symm.trans l) with q|q
  · exact (a (z.trans q.symm)).elim
  · exact .inl ⟨z,q⟩
  · exact .inr ⟨z,q⟩
  exact (a (z.trans q.symm)).elim

end Jones.Arborescent.Pillow.Geometry.Screen
