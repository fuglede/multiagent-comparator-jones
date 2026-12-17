import ArborescentTopology.ShortConjugate

/-!
# A torsion triangle in a free product lies in a single conjugate factor
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

def Common (x y : CoprodI F) :=
  ∃ (c : CoprodI F) (i : Bool) (a b : F i), x = MulAut.conj c (of a) ∧ y = MulAut.conj c (of b)

theorem Common.move (h : Common x y) (c : CoprodI F) :
    Common (MulAut.conj c x) (MulAut.conj c y) := by
  obtain ⟨k,i,a,b,rfl,rfl⟩ := h
  exact ⟨c*k,i,a,b,by rw [map_mul,MulAut.mul_apply],by rw [map_mul,MulAut.mul_apply]⟩

theorem finite_move (x c : CoprodI F) :
    IsOfFinOrder (MulAut.conj c x) ↔ IsOfFinOrder x :=
  finite_conj (MulAut.conj c).toMonoidHom (MulAut.conj c).injective _

theorem of_move (a b : F i) : of (MulAut.conj a b) = MulAut.conj (of a) (of b) := by
  rw [MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]

theorem Runs.strip_left (r : Runs i j x) :
    ∃ (a : F i) (t : CoprodI F), x = of a * t ∧ len t < len x := by
  obtain ⟨a,h,p⟩ := r.first
  refine ⟨a,?_⟩
  rcases p with ⟨_,b⟩|⟨k,t,d,q,rfl⟩
  · exact ⟨1,by rw [mul_one,b],by rw [len_one];exact r.positive⟩
  exact ⟨t,rfl,by rw [(singleton h).1.add q d,(singleton h).2];omega⟩

theorem Runs.strip_right (r : Runs i j x) :
    ∃ (a : F j) (t : CoprodI F), x = t * of a ∧ len t < len x := by
  obtain ⟨a,h,p⟩ := r.last
  refine ⟨a,?_⟩
  rcases p with ⟨_,b⟩|⟨k,t,d,q,rfl⟩
  · exact ⟨1,by rw [one_mul,b],by rw [len_one];exact r.positive⟩
  exact ⟨t,rfl,by rw [q.add (singleton h).1 d,(singleton h).2];omega⟩

theorem two_letters {a : F i} {b : F j} {c : CoprodI F}
    (e : a ≠ 1) (f : b ≠ 1) (t : IsOfFinOrder (of a * MulAut.conj c (of b))) :
    Common (of a) (MulAut.conj c (of b)) := by
  by_cases u : c = 1
  · subst c
    rw [map_one,MulAut.one_apply] at t ⊢
    by_cases v : i = j
    · subst j
      exact ⟨1,i,a,b,by rw [map_one,MulAut.one_apply],by rw [map_one,MulAut.one_apply]⟩
    exact (((singleton e).1.glue (singleton f).1 v).infinite (Ne.symm v) t).elim
  obtain ⟨k,l,s⟩ := runs_of_ne u
  by_cases g : k = i
  · subst k
    obtain ⟨d,w,m,n⟩ := s.strip_left
    have r := (map_ne_one_iff _ (MulAut.conj d⁻¹).injective).mpr e
    have p : MulAut.conj (of d) (of (MulAut.conj d⁻¹ a)) = of a := by
      rw [of_move,map_inv,map_inv,MulAut.apply_inv_self]
    have q : MulAut.conj (of d) (MulAut.conj w (of b)) = MulAut.conj c (of b) := by
      rw [m,map_mul,MulAut.mul_apply]
    have h := two_letters (c := w) r f (by
      rw [← finite_move _ (of d),map_mul,p,q];exact t)
    have h' := h.move (of d)
    rwa [p,q] at h'
  by_cases v : l = j
  · subst l
    obtain ⟨d,w,m,n⟩ := s.strip_right
    have p : MulAut.conj c (of b) = MulAut.conj w (of (MulAut.conj d b)) := by
      rw [m,map_mul,MulAut.mul_apply,of_move]
    rw [p] at t ⊢
    exact two_letters e ((map_ne_one_iff _ (MulAut.conj d).injective).mpr f) t
  have r := ((singleton e).1.glue s (Ne.symm g)).glue (singleton f).1 v
  have d := r.glue s.reverse (Ne.symm v)
  rw [MulAut.conj_apply,← mul_assoc,← mul_assoc] at t
  exact (d.infinite g t).elim
termination_by len c

theorem common_factor (e : x ≠ 1) (f : y ≠ 1) (a : IsOfFinOrder x) (b : IsOfFinOrder y)
    (t : IsOfFinOrder (x*y)) : Common x y := by
  obtain ⟨c,i,u,g,rfl⟩ := torsion_letter e a
  obtain ⟨d,j,v,h,rfl⟩ := torsion_letter f b
  have p : MulAut.conj c (MulAut.conj (c⁻¹*d) (of v)) = MulAut.conj d (of v) := by
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel_left]
  have r := two_letters (c := c⁻¹*d) g h (by rw [← finite_move _ c,map_mul,p];exact t)
  have s := r.move c
  rwa [p] at s

end Jones.Arborescent.Pillow.Geometry.Reduced
