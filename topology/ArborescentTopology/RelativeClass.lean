import ArborescentTopology.ZeroCover

/-!
# Nonzero classes with exact restriction to the boundary
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

attribute [local instance] Branched.two_pos

variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [AddCommGroup G]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B} {i : Torus → X}

theorem zero_exact : Exact (0 : Cochain X G) :=
  ⟨0,fun _ => Eventually.of_forall fun _ => (sub_zero (0:G)).symm⟩

omit [TopologicalSpace X] in
theorem row_zero (f : Torus → X) : Row (pull (0 : Cochain X G) f) 0 0 :=
  Row.of_exact zero_exact

theorem Traces.nonexact {c : Cochain X G} {x : V} {a : G} (t : Traces i x c a)
    (k : Continuous i) (p : Primitive x) (h : a ≠ 0) : ¬ Exact c := by
  intro u
  have v : Traces i x c 0 := by
    unfold Traces
    rw [smul_zero,smul_zero,neg_zero]
    exact Row.of_exact (u.pullback k)
  exact h (t.unique v p)

/-- A nonzero cyclic-coefficient class in the kernel of restriction. -/
def HasKernel (i : Torus → X) :=
  ∃ (n : ℕ) (c : Cochain X (ZMod n)), Closed c ∧ Row (pull c i) 0 0 ∧ ¬ Exact c

theorem HasKernel.mark (u : HasKernel i) (g : M.Marking) :
    HasKernel (i ∘ lift g) := by
  obtain ⟨n,c,k,t,z⟩ := u
  have a := t.chart g
  simp only [smul_zero,add_zero] at a
  exact ⟨n,c,k,a,z⟩

theorem nonzero_sewn (P : Ports Z X Y) {a : Cochain X G} {b : Cochain Y G}
    {c : Cochain P.Space G} (l : Exact (pull c P.left - a)) (r : Exact (pull c P.right - b))
    (h : ¬ Exact a ∨ ¬ Exact b) : ¬ Exact c := by
  intro e
  rcases h with t|t
  · exact t (by simpa using (e.pullback P.left_continuous).sub l)
  exact t (by simpa using (e.pullback P.right_continuous).sub r)

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

theorem sum_kernel {n : ℕ} {a : Cochain X (ZMod n)} {b : Cochain Y (ZMod n)}
    (p : Closed a) (q : Closed b) {u v : ZMod n}
    (l : Row (pull a C.port) u 0) (r : Row (pull b D.port) v 0) (e : u+v = 0)
    (d : ¬ Exact a ∨ ¬ Exact b) : HasKernel (horizontal_sum C D).port := by
  have t : Exact (pull a (attachments C D).l - pull b (attachments C D).r) :=
    ((l.belt_period true).exact_iff (r.belt_period false)).mpr rfl
  obtain ⟨c,k,j,m⟩ := sew (attachments C D) p q t
  have g := (horizontal_boundary C D k (l.congr (j.pullback C.embedding.continuous))
    (r.congr (m.pullback D.embedding.continuous))).1
  rw [e] at g
  exact ⟨n,c,k,g,nonzero_sewn _ j m d⟩

theorem kernel_left (D : TangleCover Y B) (h : HasKernel C.port) :
    HasKernel (horizontal_sum C D).port := by
  obtain ⟨n,c,k,t,z⟩ := h
  exact sum_kernel k zero_exact.closed t (row_zero _) (add_zero _) (.inl z)

theorem kernel_right (C : TangleCover X A) (h : HasKernel D.port) :
    HasKernel (horizontal_sum C D).port := by
  obtain ⟨n,c,k,t,z⟩ := h
  exact sum_kernel zero_exact.closed k (row_zero _) t (add_zero _) (.inr z)

theorem filling_kernel (h : HasKernel C.port ∨ HasKernel D.port) :
    ∃ (n : ℕ) (c : Cochain (filling C D).Space (ZMod n)), Closed c ∧ ¬ Exact c := by
  have extend {n : ℕ} {a : Cochain X (ZMod n)} {b : Cochain Y (ZMod n)}
      (p : Closed a) (q : Closed b) (l : Row (pull a C.port) 0 0)
      (r : Row (pull b D.port) 0 0) (d : ¬ Exact a ∨ ¬ Exact b) :
      ∃ c : Cochain (filling C D).Space (ZMod n), Closed c ∧ ¬ Exact c := by
    have t : Exact (pull a (filling C D).l - pull b (filling C D).r) :=
      (l.exact_iff r.reflect).mpr ⟨(neg_zero).symm,rfl⟩
    obtain ⟨c,k,j,m⟩ := sew (filling C D) p q t
    exact ⟨c,k,nonzero_sewn _ j m d⟩
  rcases h with ⟨n,c,k,t,z⟩|⟨n,c,k,t,z⟩
  · exact ⟨n,extend k zero_exact.closed t (row_zero _) (.inl z)⟩
  exact ⟨n,extend zero_exact.closed k (row_zero _) t (.inr z)⟩

end Jones.Arborescent.Pillow.Geometry.Periods
