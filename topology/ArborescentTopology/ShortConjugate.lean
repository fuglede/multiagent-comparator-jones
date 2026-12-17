import ArborescentTopology.StraightWords

/-!
# Cyclic reduction and separation of the two free factors
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

theorem reduce {x : CoprodI F} (p : x ≠ 1) : ∃ c : CoprodI F,
    (∃ (i : Bool) (a : F i), a ≠ 1 ∧ MulAut.conj c x = of a) ∨
    (∃ i j, j ≠ i ∧ Runs i j (MulAut.conj c x)) := by
  obtain ⟨i,j,r⟩ := runs_of_ne p
  by_cases e : j = i
  · subst j
    obtain ⟨a,h,l⟩ := r.first
    rcases l with ⟨_,m⟩|⟨k,t,d,q,m⟩
    · exact ⟨1,.inl ⟨i,a,h,by simpa [MulAut.conj_apply] using m⟩⟩
    have u : MulAut.conj (of a)⁻¹ x = t * of a := by
      rw [MulAut.conj_apply,m,inv_mul_cancel_left,inv_inv]
    have n : t * of a ≠ 1 := by rw [← u];exact (map_ne_one_iff _ (MulAut.conj _).injective).mpr p
    have b : len (t * of a) < len x := by
      have g := q.loss (singleton h).1
      rw [m,(singleton h).1.add q d]
      omega
    obtain ⟨c,v⟩ := reduce n
    refine ⟨c * (of a)⁻¹,?_⟩
    rw [map_mul,MulAut.mul_apply,u]
    exact v
  exact ⟨1,.inr ⟨i,j,e,by simpa [MulAut.conj_apply] using r⟩⟩
termination_by len x

theorem finite_conj {A B : Type} [Group A] [Group B] (f : A →* B)
    (inj : Function.Injective f) (a : A) : IsOfFinOrder (f a) ↔ IsOfFinOrder a := by
  simp only [isOfFinOrder_iff_pow_eq_one,← map_pow,map_eq_one_iff f inj]

theorem torsion_letter (p : x ≠ 1) (t : IsOfFinOrder x) :
    ∃ c : CoprodI F, ∃ (i : Bool) (a : F i), a ≠ 1 ∧ x = MulAut.conj c (of a) := by
  obtain ⟨c,h|⟨i,j,e,r⟩⟩ := reduce p
  · obtain ⟨i,a,k,l⟩ := h
    exact ⟨c⁻¹,i,a,k,by rw [← l,map_inv,MulAut.inv_apply_self]⟩
  let v := MulAut.conj c
  exact (r.infinite e ((finite_conj v.toMonoidHom v.injective x).mpr t)).elim

theorem isolated {a b : F i} (h : a ≠ 1) (g : MulAut.conj x (of a) = of b) :
    ∃ w : F i, x = of w := by
  by_cases t : x = 1
  · exact ⟨1,by rw [t,map_one]⟩
  obtain ⟨k,l,s⟩ := runs_of_ne t
  have left (m : Bool) (z : CoprodI F) (q : Runs k m z) (e : m ≠ i)
      (u : F i) (j : u ≠ 1) (d : MulAut.conj z (of u) = of b) : False := by
    have p := (singleton j).1
    have H := congrArg len d
    rw [MulAut.conj_apply,(q.glue p e).add q.reverse (Ne.symm e),q.add p e,
      (singleton j).2] at H
    have := q.positive
    have := len_of_le b
    omega
  by_cases e : l = i
  · subst l
    obtain ⟨v,j,(⟨_,r⟩|⟨m,z,f,q,r⟩)⟩ := s.last
    · exact ⟨v,r⟩
    have d : MulAut.conj z (of (MulAut.conj v a)) = of b := by
      rw [r,map_mul,MulAut.mul_apply] at g
      suffices of (MulAut.conj v a) = MulAut.conj (of v) (of a) by rw [this];exact g
      rw [MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
    exact (left m z q f _ ((map_ne_one_iff _ (MulAut.conj v).injective).mpr h) d).elim
  exact (left l x s e a h g).elim

end Jones.Arborescent.Pillow.Geometry.Reduced
