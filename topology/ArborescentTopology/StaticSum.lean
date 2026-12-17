import ArborescentTopology.StaticUnion

/-!
# The zero-denominator case of horizontal assembly
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

attribute [local instance] Branched.two_pos

variable {A B : Set Ball} {U : Piece A} {W : Piece B} {x y : V}
variable {n : ℤ}

theorem left_unit (a : Primitive (x.sum y)) (e : y.q = 0) : V.UnitVal x.q := by
  obtain ⟨i,j,k⟩ := a.parts.2.2
  rw [e,mul_zero,add_zero,mul_comm] at k
  exact Int.eq_one_or_neg_one_of_mul_eq_one k

theorem right_unit (a : Primitive (x.sum y)) (e : x.q = 0) : V.UnitVal y.q := by
  obtain ⟨i,j,k⟩ := a.parts.2.2
  rw [e,mul_zero,zero_add,mul_comm] at k
  exact Int.eq_one_or_neg_one_of_mul_eq_one k

theorem left_zero (p : Profile U.cover.port x) (q : Profile W.cover.port y)
    (a : Primitive (x.sum y)) {c : Cochain (attachments U.cover W.cover).Space ℤ}
    (h : Closed c) (u : Traces (outer U.cover W.cover) (x.sum y) c (-n))
    (e : x.q = 0) :
    Function.Bijective (onOne (lifted (attachments U.cover W.cover) c).L.continuous) := by
  let P := attachments U.cover W.cover
  have t := (weights p q a h u).2.1
  rw [e,mul_zero,neg_zero] at t
  have k := static q W.cover.embedding.continuous (right_unit a e) false
    (h.pullback P.right_continuous) t (P.b.continuous.isClosedEmbedding P.b.injective) (overlap P c)
  exact (lifted P c).keep_left k.1 k.2

theorem right_zero (p : Profile U.cover.port x) (q : Profile W.cover.port y)
    (a : Primitive (x.sum y)) {c : Cochain (attachments U.cover W.cover).Space ℤ}
    (h : Closed c) (u : Traces (outer U.cover W.cover) (x.sum y) c (-n))
    (e : y.q = 0) :
    Function.Bijective (onOne (lifted (attachments U.cover W.cover) c).R.continuous) := by
  let P := attachments U.cover W.cover
  have t := (weights p q a h u).1
  rw [e,mul_zero,neg_zero] at t
  have k := static p U.cover.embedding.continuous (left_unit a e) true
    (h.pullback P.left_continuous) t (P.a.continuous.isClosedEmbedding P.a.injective) rfl
  exact (lifted P c).keep_right k.1 k.2

end Jones.Arborescent.Pillow.Geometry.Alexander
