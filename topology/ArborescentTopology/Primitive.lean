import ArborescentTopology.SumPeriods

/-!
# Bézout identities at primitive nodes and their effect on group-valued periods
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

def Primitive (x : V) := ∃ i j : ℤ, i*x.q + j*x.p = 1

variable {x y : V} {G : Type} [AddCommGroup G]

theorem Primitive.of_pair (h : V.UnitVal (x.pair y)) : Primitive x := by
  rcases h with e|e
  · exact ⟨y.p,y.q,by unfold V.pair at e;grind⟩
  exact ⟨-y.p,-y.q,by unfold V.pair at e;grind⟩

theorem Primitive.of_mark {m : M} (h : Primitive (m.act x)) : Primitive x := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i*m.a+j*m.c,i*m.b+j*m.d,by simp only [M.act] at e;grind⟩

theorem Primitive.parts (h : Primitive (x.sum y)) :
    Primitive x ∧ Primitive y ∧ ∃ i j : ℤ, i*x.q+j*y.q = 1 := by
  obtain ⟨i,j,e⟩ := h
  simp only [V.sum] at e
  exact ⟨⟨i*y.q+j*y.p,j*y.q,by grind⟩,
    ⟨i*x.q+j*x.p,j*x.q,by grind⟩,⟨i*y.q+j*y.p,j*x.p,by grind⟩⟩

theorem bezout {i j q p : ℤ} (e : i*q+j*p = 1) (a : G) :
    i • q • a + j • p • a = a := by
  rw [← mul_zsmul,← mul_zsmul,← add_zsmul,e,one_zsmul]

theorem Primitive.inject {a b : G} (h : Primitive x) (q : x.q • a = x.q • b)
    (p : x.p • a = x.p • b) : a = b := by
  obtain ⟨i,j,e⟩ := h
  exact (bezout e a).symm.trans (by rw [q,p,bezout e])

theorem Primitive.split {a b : G} (h : Primitive (x.sum y)) (s : x.q • a = y.q • b) :
    ∃ g, a = y.q • g ∧ b = x.q • g := by
  obtain ⟨i,j,e⟩ := h.parts.2.2
  refine ⟨i • b + j • a,?_,?_⟩
  · rw [zsmul_add,smul_comm y.q i,smul_comm y.q j,← s,bezout e]
  rw [zsmul_add,smul_comm x.q i,smul_comm x.q j,s,bezout e]

theorem Primitive.solve {a b : G} (h : Primitive x) (s : x.q • a + x.p • b = 0) :
    ∃ g, a = -(x.p • g) ∧ b = x.q • g := by
  obtain ⟨i,j,e⟩ := h
  have t := eq_neg_of_add_eq_zero_left s
  refine ⟨i • b - j • a,?_,?_⟩
  · rw [zsmul_sub,smul_comm x.p i,smul_comm x.p j,neg_sub,sub_eq_add_neg,← smul_neg,
      ← t,add_comm,bezout e]
  rw [zsmul_sub,smul_comm x.q i,smul_comm x.q j,t,smul_neg,sub_neg_eq_add,bezout e]

end Jones.Arborescent.Pillow.Geometry.Periods
