import ArborescentTopology.Profile

/-!
# Primitive sums have one free period with the expected boundary vector
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Patch
attribute [local instance] Branched.two_pos

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B} {x y : V}

theorem traces_sum {c : Cochain (attachments C D).Space G} {g : G}
    (h : Closed c) (l : Traces C.port x (pull c (attachments C D).left) (y.q • g))
    (r : Traces D.port y (pull c (attachments C D).right) (x.q • g)) :
    Traces (outer C D) (x.sum y) c g := by
  have t := (horizontal_boundary C D h l r).1
  unfold Traces
  simp only [V.sum,add_zsmul,mul_zsmul,neg_add,smul_comm x.q y.p]
  exact t

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

theorem Profile.sum (p : Profile C.port x) (q : Profile D.port y) (m : Primitive (x.sum y)) :
    Profile (horizontal_sum C D).port (x.sum y) where
  primitive := m
  restrict := by
    intro G _ c h
    obtain ⟨a,u,w⟩ := p.restrict (h.pullback (attachments C D).left_continuous)
    obtain ⟨b,v,z⟩ := q.restrict (h.pullback (attachments C D).right_continuous)
    obtain ⟨g,rfl,rfl⟩ := m.split (horizontal_boundary C D h u v).2
    exact ⟨g,traces_sum h u v,fun e =>
      (exact_sewn _).mpr ⟨w (by rw [e,smul_zero]),z (by rw [e,smul_zero])⟩⟩
  extend := by
    intro G _ g
    obtain ⟨a,h,u⟩ := p.extend (y.q • g)
    obtain ⟨b,k,v⟩ := q.extend (x.q • g)
    have t : Exact (pull a (attachments C D).l - pull b (attachments C D).r) :=
      ((Row.belt_period u true).exact_iff (Row.belt_period v false)).mpr (smul_comm _ _ _)
    obtain ⟨c,w,l,r⟩ := sew (attachments C D) h k t
    exact ⟨c,w,traces_sum w (u.congr C.embedding.continuous l)
      (v.congr D.embedding.continuous r)⟩

end Jones.Arborescent.Pillow.Geometry.Periods
