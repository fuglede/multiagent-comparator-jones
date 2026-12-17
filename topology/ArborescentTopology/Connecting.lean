import ArborescentTopology.Cohomology

/-!
# The connecting homomorphism of a closed union
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

namespace UnionSquare

variable {Z X Y T : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] (Q : UnionSquare Z X Y T)

def junction (u : H0 Z) : Cycles T :=
  ⟨(Q.jump_exists (local_value u)).choose,(Q.jump_exists (local_value u)).choose_spec.1⟩

theorem jump (u : H0 Z) : Q.Jump (Q.junction u).val u.val :=
  (Q.jump_exists (local_value u)).choose_spec.2

theorem jump_add {a b : Cochain T ℚ} {u v : Z → ℚ} (h : Q.Jump a u) (k : Q.Jump b v) :
    Q.Jump (a+b) (u+v) := by
  obtain ⟨f,g,l,r,e⟩ := h
  obtain ⟨F,H,L,R,d⟩ := k
  exact ⟨f+F,g+H,l.add L,r.add R,fun z => by
    simp only [Pi.add_apply,← e,← d];abel⟩

theorem jump_smul {a : Cochain T ℚ} {u : Z → ℚ} (h : Q.Jump a u) (s : ℚ) :
    Q.Jump (s • a) (s • u) := by
  obtain ⟨f,g,l,r,e⟩ := h
  exact ⟨s • f,s • g,scalar_potential l s,scalar_potential r s,fun z => by
    simp only [Pi.smul_apply,← e,smul_sub]⟩

def connect : H0 Z →ₗ[ℚ] H1 T where
  toFun u := cls (Q.junction u)
  map_add' u v := by
    rw [← Submodule.Quotient.mk_add]
    exact (cls_eq _ _).mpr ((Q.jump _).unique (Q.jump_add (Q.jump u) (Q.jump v)))
  map_smul' s u := by
    rw [RingHom.id_apply,← Submodule.Quotient.mk_smul]
    exact (cls_eq _ _).mpr ((Q.jump _).unique (Q.jump_smul (Q.jump u) s))

theorem connect_eq {a : Cycles T} {u : H0 Z} (h : Q.Jump a.val u.val) :
    Q.connect u = cls a := (cls_eq _ _).mpr ((Q.jump u).unique h)

def restrictZero : H0 T →ₗ[ℚ] H0 X × H0 Y :=
  (onZero Q.L.continuous).prod (onZero Q.R.continuous)

def differenceZero : H0 X × H0 Y →ₗ[ℚ] H0 Z :=
  (-onZero Q.a.continuous).coprod (onZero Q.b.continuous)

theorem difference_value (f : H0 X) (g : H0 Y) (z : Z) :
    (Q.differenceZero (f,g)).val z = g.val (Q.r z) - f.val (Q.l z) := by
  change -f.val (Q.l z) + g.val (Q.r z) = _
  rw [sub_eq_add_neg,add_comm]

def restrictOne : H1 T →ₗ[ℚ] H1 X × H1 Y :=
  (onOne Q.L.continuous).prod (onOne Q.R.continuous)

def differenceOne : H1 X × H1 Y →ₗ[ℚ] H1 Z :=
  (-onOne Q.a.continuous).coprod (onOne Q.b.continuous)

theorem difference_class (a : Cycles X) (b : Cycles Y) :
    Q.differenceOne (cls a,cls b) = 0 ↔ Exact (pull a.val Q.l - pull b.val Q.r) := by
  change -cls (restrictCycles Q.a.continuous a) + cls (restrictCycles Q.b.continuous b) = 0 ↔ _
  rw [neg_add_eq_zero]
  exact cls_eq _ _

theorem restrictions_zero (a : Cycles T) :
    Q.restrictOne (cls a) = 0 ↔ Exact (pull a.val Q.left) ∧ Exact (pull a.val Q.right) := by
  rw [Prod.ext_iff]
  exact and_congr (cls_zero _) (cls_zero _)

end UnionSquare

end Jones.Arborescent.Pillow.Geometry.Alexander
