import ArborescentTopology.Unwind

/-!
# Additive characters on the double cover of the boundary
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Patch

variable {X Y G : Type} [TopologicalSpace X] [AddCommGroup G]

theorem displacement [PreconnectedSpace X] {c : Cochain Y G} {p : X → Y} {F : X → G}
    (h : Potential (pull c p) F) (u : X → X) (k : Continuous u) (e : ∀ x, p (u x) = p x)
    (x y : X) : F (u x) - F x = F (u y) - F y := by
  have t := h.pullback k
  rw [show pull (pull c p) u = pull c p by funext a b; simp [pull,e]] at t
  exact sub_eq_sub_iff_sub_eq_sub.mp (t.unique h y x)

theorem integer_period (f : ℤ → G) (a : G) (h : ∀ i, f (i+1) = f i + a) (n : ℤ) :
    f n = f 0 + n • a := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i e => rw [h,e,add_zsmul,one_zsmul,add_assoc]
  | pred i e =>
    have t := h (-(i:ℤ)-1)
    rw [sub_add_cancel,e] at t
    rw [sub_zsmul,one_zsmul,← add_assoc,t]
    abel

def Row (c : Cochain Torus G) (a b : G) :=
  ∃ F, Potential (pull c wrap) F ∧
    ∀ z k, F (period z k) = F z + k.q • a + k.p • b

theorem plane_potential {c : Cochain Torus G} (h : Closed c) : Exact (pull c wrap) := by
  let H : C(I × Plane,Torus) :=
    ⟨fun z => wrap (z.1.val*z.2.1,z.1.val*z.2.2),
      wrap_quotient.continuous.comp (show Continuous
        (fun z : I × Plane => (z.1.val*z.2.1,z.1.val*z.2.2)) by fun_prop)⟩
  have t := h.contract H (wrap (0,0)) (fun y => by
    change wrap (((0:I):ℝ)*_,((0:I):ℝ)*_) = _
    simp)
  have e : (fun y => H (1,y)) = wrap := by
    funext y
    change wrap (((1:I):ℝ)*_,((1:I):ℝ)*_) = _
    simp
  rwa [e] at t

theorem Closed.row {c : Cochain Torus G} (h : Closed c) : ∃ a b, Row c a b := by
  obtain ⟨F,u⟩ := plane_potential h
  let D k := F (period (0,0) k) - F (0,0)
  have v (z : Plane) (k : V) : F (period z k) = F z + D k := by
    rw [← sub_eq_iff_eq_add']
    exact displacement u (fun x => period x k) (by unfold period;fun_prop)
      (fun x => wrap_period x k) z (0,0)
  have m (z : Plane) (i j : ℤ) :
      F (period z ⟨i,j⟩) = F z + i • D ⟨1,0⟩ + j • D ⟨0,1⟩ := by
    have l := integer_period (fun n => F (period z ⟨n,0⟩)) (D ⟨1,0⟩)
      (fun n => by
        rw [← v]
        apply congrArg F
        simp [period]
        ring) i
    have r := integer_period (fun n => F (period z ⟨i,n⟩)) (D ⟨0,1⟩)
      (fun n => by
        rw [← v]
        apply congrArg F
        simp [period]
        ring) j
    rw [r,l]
    simp [period]
  exact ⟨_,_,F,u,fun z k => m z k.q k.p⟩

namespace Row

variable {a b d e : G} {c v : Cochain Torus G}

theorem unique (p : Row c a b) (q : Row c d e) : a = d ∧ b = e := by
  obtain ⟨F,x,u⟩ := p
  obtain ⟨H,y,w⟩ := q
  have t (k : V) := x.unique y (0,0) (period (0,0) k)
  constructor
  · simpa [u,w] using t ⟨1,0⟩
  · simpa [u,w] using t ⟨0,1⟩

theorem sub (p : Row c a b) (q : Row v d e) : Row (c-v) (a-d) (b-e) := by
  obtain ⟨F,x,u⟩ := p
  obtain ⟨H,y,w⟩ := q
  refine ⟨_,x.sub y,?_⟩
  intro z k
  simp only [Pi.sub_apply,u,w,zsmul_sub]
  abel

theorem zero (p : Row c 0 0) : Exact c := by
  obtain ⟨F,x,u⟩ := p
  apply exact_down wrap_quotient x
  intro z t e
  obtain ⟨k,rfl⟩ := wrap_eq.mp e
  simp [u]

theorem of_exact (h : Exact c) : Row c 0 0 := by
  obtain ⟨F,p⟩ := h
  exact ⟨_,p.pullback wrap_quotient.continuous,fun z k => by simp [wrap_period]⟩

theorem exact_iff (p : Row c a b) (q : Row v d e) : Exact (c-v) ↔ a = d ∧ b = e := by
  constructor
  · intro t
    have h := (p.sub q).unique (of_exact t)
    exact ⟨sub_eq_zero.mp h.1,sub_eq_zero.mp h.2⟩
  rintro ⟨rfl,rfl⟩
  exact zero (by simpa using p.sub q)

theorem realize (a b : G) : ∃ c : Cochain Torus G, Closed c ∧ Row c a b := by
  have l : Continuous (Prod.fst : Torus → Angle) := continuous_fst
  have r : Continuous (Prod.snd : Torus → Angle) := continuous_snd
  refine ⟨_,((turn_closed a).pullback l).add ((turn_closed b).pullback r),
    _,((winding_potential a).pullback (continuous_fst (Y := ℝ))).add
      ((winding_potential b).pullback (continuous_snd (X := ℝ))),?_⟩
  intro z k
  simp only [Pi.add_apply,Function.comp_apply,period,winding_period]
  abel

end Row

end Jones.Arborescent.Pillow.Geometry.Periods
