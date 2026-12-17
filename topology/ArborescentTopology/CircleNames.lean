import ArborescentTopology.CircleChange

/-!
# Relabeling double points without interchanging their two heights
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Periods
open scoped Classical

namespace Sense

variable {F G : Plane ≃ₜ Plane} {m n : ℤ} {X : Type} [TopologicalSpace X]

open LocalCrossing

variable {K : Set RoundThree} {k : ℕ} {u : Angle ≃ₜ K} {D : Crossings K k} {i : Fin k}

open CircuitOrder

abbrev visits (e : Equiv.Perm (Fin k)) := e.prodCongr (Equiv.refl Bool)

def Matches (D E : Crossings K k) (e : Equiv.Perm (Fin k)) :=
  ∀ i, D.hi i = E.hi (e i) ∧ D.lo i = E.lo (e i)

theorem names (D E : Crossings K k) : ∃ e, Matches D E e := by
  have t (i) : ∃ j, D.hi i = E.hi j ∧ D.lo i = E.lo j := by
    obtain ⟨j,r⟩ := (E.pair _ _ (D.same i)).resolve_left (D.disjoint i i)
    rcases r with a|⟨a,b⟩
    · exact ⟨j,a⟩
    have q := D.above i
    rw [a,b] at q
    exact ((E.above j).not_gt q).elim
  choose e m using t
  have j : Function.Injective e := fun x y h =>
    D.distinct ((m x).1.trans ((congrArg E.hi h).trans (m y).1.symm))
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp j),m⟩

variable {E : Crossings K k} {e : Equiv.Perm (Fin k)}
    {v : Angle ≃ₜ K} {f : ℝ → ℝ} {a b : ℝ}

theorem Matches.at (h : Matches D E e) (x : Visit k) :
    D.atVisit x = E.atVisit (visits e x) := by
  rcases x with ⟨i,_|_⟩
  · exact (h i).1
  exact (h i).2

theorem Matches.sign (h : Matches D E e) (P : Projection K k) (u v : Angle ≃ₜ K) (i) :
    signAt u D i = signAt v E (e i) := by
  obtain ⟨F,z⟩ := chart_exists P v D i
  have j : Chart v E (e i) F := by
    intro b
    change RunsOn v (E.atVisit (visits e (i,b))) F b
    rw [← h.at]
    exact z b
  rw [sign_change P u v,z.sign,j.sign,face,face,(h i).1]

theorem Matches.index (h : Matches D E e) (q : Change u v f) (x : Visit k) (a : ℝ) :
    phase (f a) = E.index v (visits e x) ↔ phase a = D.index u x := by
  rw [Crossings.index,Crossings.index,Function.comp_apply,Function.comp_apply,
    v.eq_symm_apply,u.eq_symm_apply,q.2,h.at]

theorem first_after {α : Type} {z : α → Angle} {π : Equiv.Perm α} {x y : α}
    (j : Function.Injective z) (p : Next z π)
    (l : phase a = z x) (m : phase b = z y) (t : a < b)
    (w : ∀ r ∈ Ioo a b, ∀ i, phase r ≠ z i) : π x = y := by
  have u : b ≤ a + CircuitOrder.dist (z x) (z (π x)) := by
    by_contra! h
    exact w _ ⟨lt_add_of_pos_right _ (CircuitOrder.positive _ _),h⟩ _ (reach l _)
  have s := CircuitOrder.length t (u.trans (by linarith [bounded (z x) (z (π x))]))
  rw [l,m] at s
  have d := (p x y).antisymm (by linarith)
  have c := congrArg phase d
  rw [value,value] at c
  exact j (sub_left_inj.mp c)

variable {π τ : Equiv.Perm (Visit k)}

theorem Matches.order (h : Matches D E e) (l : Next (D.index u) π) (m : Next (E.index v) τ) :
    (∀ x, visits e (π x) = τ (visits e x)) ∨
    (∀ x, visits e (π x) = τ.symm (visits e x)) := by
  rcases Nat.eq_zero_or_pos k with rfl|a
  · exact .inl fun x => Fin.elim0 x.1
  have := visit_nontrivial a
  obtain ⟨f,c,t⟩ := change u v
  rcases t with p|p
  · left
    intro x
    obtain ⟨r,s,w,y,g,_,b⟩ := l.arc (D.index_injective u) x
    refine (first_after (E.index_injective v) m ((h.index c _ _).mpr w)
      ((h.index c _ _).mpr y) (p g) ?_).symm
    intro z t i
    obtain ⟨j,rfl⟩ := (visits e).surjective i
    obtain ⟨q,d,rfl⟩ := intermediate_value_Ioo g.le c.1.continuousOn t
    exact fun k => b q d j ((h.index c _ _).mp k)
  right
  intro x
  obtain ⟨r,s,w,y,g,_,b⟩ := l.arc (D.index_injective u) x
  apply τ.eq_symm_apply.mpr
  refine first_after (E.index_injective v) m ((h.index c _ _).mpr y)
    ((h.index c _ _).mpr w) (p g) ?_
  intro z t i
  obtain ⟨j,rfl⟩ := (visits e).surjective i
  obtain ⟨q,d,rfl⟩ := intermediate_value_Ioo' g.le c.1.continuousOn t
  exact fun k => b q d j ((h.index c _ _).mp k)

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
