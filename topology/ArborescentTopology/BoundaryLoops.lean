import ArborescentTopology.CoverFirst

/-!
# Actual slope loops in the torus and their induced classes
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

attribute [local instance] Branched.two_pos
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]

def induced {f : X → Y} (h : Continuous f) (x : X) : First X x →+ First Y (f x) :=
  MonoidHom.toAdditive (Group.Abelianization.map (FundamentalGroup.map ⟨f,h⟩ x))

theorem induced_class {x : X} {f : X → Y} (h : Continuous f) (p : FundamentalGroup X x) :
    induced h x (classOf p) = classOf (FundamentalGroup.map ⟨f,h⟩ x p) :=
  congrArg Additive.ofMul (Group.Abelianization.map_of _ _)

theorem evaluate_induced {f : X → Y} (h : Continuous f) {c : Cochain Y G} (t : Closed c)
    (x : X) (a : First X x) :
    evaluate t (f x) (induced h x a) = evaluate (t.pullback h) x a := by
  obtain ⟨p,rfl⟩ := class_onto x a
  rw [induced_class,evaluate_class,evaluate_class]
  exact (integral_pull (t.pullback h) p.toPath t ⟨f,h⟩ rfl).symm

def straight (z : Plane) (d : V) (t : I) : Plane :=
  (z.1+2*t.val*d.q,z.2+2*t.val*d.p)

theorem straight_start (z d) : straight z d 0 = z := by simp [straight]
theorem straight_end (z d) : straight z d 1 = period z d := by simp [straight,period]
theorem straight_continuous (z d) : Continuous (straight z d) := by unfold straight;fun_prop

def curve (z : Plane) (d : V) : _root_.Path (wrap z) (wrap z) :=
  ⟨⟨wrap ∘ straight z d,wrap_quotient.continuous.comp (straight_continuous z d)⟩,
    by simp [straight_start],by simp [straight_end,wrap_period]⟩

def cycle (z : Plane) (d : V) : First Torus (wrap z) :=
  classOf (.of (.mk (curve z d)))

theorem cycle_value {c : Cochain Torus G} {a b : G} (h : Closed c) (t : Row c a b)
    (z : Plane) (d : V) :
    evaluate h (wrap z) (cycle z d) = d.q • a + d.p • b := by
  obtain ⟨F,u,v⟩ := t
  rw [cycle,evaluate_class]
  change integral h (.mk (curve z d)) = _
  rw [integrate h (curve z d) (u.pullback (straight_continuous z d))]
  simp only [Function.comp_apply,straight_end,straight_start,v]
  abel

theorem cycle_inclusion {i : Torus → X} (k : Continuous i)
    {c : Cochain X G} {a : G} {v : V} (h : Closed c) (t : Traces i v c a)
    (z : Plane) (d : V) :
    evaluate h (i (wrap z)) (induced k (wrap z) (cycle z d)) =
      (v.q*d.p-v.p*d.q) • a := by
  rw [evaluate_induced,cycle_value (h.pullback k) t,smul_neg,← mul_zsmul,← mul_zsmul,
    mul_comm d.q,mul_comm d.p,sub_zsmul]
  abel

theorem cycle_chart {c : Cochain Torus G} {a b : G} (h : Closed c) (t : Row c a b)
    (g : M.Marking) (z : Plane) (d : V) :
    evaluate h _ (induced (lift_continuous g) (wrap z) (cycle z d)) =
    evaluate h _ (cycle (affine g z) (g.linearPart.act d)) := by
  rw [evaluate_induced,cycle_value _ (t.chart g),cycle_value _ t]
  simp only [M.act,zsmul_add,add_zsmul,← mul_zsmul,mul_comm d.q,mul_comm d.p]
  abel

end Jones.Arborescent.Pillow.Geometry.Periods
