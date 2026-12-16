import Proofs.ConwayRawExceptional

/-! No supplied curvature or local estimate in the rational triple theorem. -/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

open Triple (Cap)
variable {x y z : C} {a b c : V}

def Product (x y z : C) := (x.a.c^2-1)*(y.a.c^2-1)*(z.a.c^2-1)
def Estimate (x y z : C) : Prop :=
  ∀ l k : Int, 576*(l:Rat) = Product x y z → (k:Rat) = K (join x y) z → Cap l k

theorem Estimate.swap (h : Estimate y x z) : Estimate x y z := by
  intro l k g c
  rw [add_comm] at c
  exact h l k (by unfold Product at *; grind) c

theorem Estimate.turn (h : Estimate y z x) : Estimate x y z := by
  intro l k g c
  rw [K_turn] at c
  exact h l k (by unfold Product at *; grind) c

theorem Estimate.sign (h : Estimate (N x) y z) : Estimate x y z := by
  intro l k g c
  exact h l k (by simp only [Product,N,Exceptional.minus,neg] at *; grind)
    (by rw [add_N,K_N]; exact c)

theorem prim (u : At x a) (v : At y b) (w : At z c) (h : Det (join x y) z) :
    Connector.Primitive a.q b.q := by
  apply Connector.slots a b c
  exact (u.unit (v.sum w)).mp h.turn.symm

private theorem diff {a b : Int} (u : Connector.Primitive a b) (i : 2 ≤ a) : a ≠ b := by
  rintro rfl
  obtain ⟨x,y,h⟩ := u
  rw [← Int.mul_add] at h
  have := unit_factor h
  omega

private theorem odd {b : Int} (u : Connector.Primitive 2 b) : b%2 ≠ 0 := by
  obtain ⟨x,y,h⟩ := u
  unfold V.UnitVal at h
  intro e
  have f : 2*x+b*y=2*(x+(b/2)*y) := by
    conv => lhs; rw [show b = 2*(b/2) by omega]
    grind
  omega

private theorem bounded {n a : Rat} (h : n*a = 1) {k : Rat}
    (i : k ≤ n) (p : 0 < k) : a ≤ 1/k := by
  have e : 0 < a := by
    apply Classical.byContradiction
    intro g
    have := mul_nonneg (show 0 ≤ n by grind) (show 0 ≤ -a by grind)
    grind
  have := mul_nonneg (show 0 ≤ n-k by grind) (show 0 ≤ a by grind)
  have f : k*(1/k) = 1 := by
    have q : k ≠ 0 := by grind
    rw [Rat.div_def,Rat.one_mul,Rat.mul_inv_cancel _ q]
  apply Classical.byContradiction
  intro g
  have := mul_pos p (show 0 < a-1/k by grind)
  grind

theorem general_case (r : Rational x) (s : Rational y) (t : Rational z)
    (h : Det (join x y) z)
    (reg : (3 ≤ x.a.c ∧ 4 ≤ y.a.c ∧ 5 ≤ z.a.c) ∨
      (x.a.c = 2 ∧ 5 ≤ y.a.c ∧ 7 ≤ z.a.c)) : Estimate x y z := by
  obtain ⟨a,p,i,u,A⟩ := r.data (by grind)
  obtain ⟨b,q,j,v,B⟩ := s.data (by grind)
  obtain ⟨c,m,k,w,C'⟩ := t.data (by grind)
  have e := A.inverse
  have f := B.inverse
  have g := C'.inverse
  have o : Triple.Boxes a b c := by
    rcases reg with ⟨l,d,t⟩|⟨l,d,t⟩
    · exact Or.inl ⟨bounded e l (by decide),bounded f d (by decide),bounded g t (by decide)⟩
    · exact Or.inr ⟨by grind,bounded f d (by decide),bounded g t (by decide)⟩
  have det : p+q+m = a*b*c ∨ p+q+m = -(a*b*c) := by
    have y1 : x.b.c*a=p := by rw [A.log.slope]; grind
    have y2 : y.b.c*b=q := by rw [B.log.slope]; grind
    have y3 : z.b.c*c=m := by rw [C'.log.slope]; grind
    have e' : (pair (join x y) z).c*(a*b*c) = p+q+m := by
      simp only [pair,join,mul,add,shift,neg]
      grind
    rw [← e']
    rcases h with d|d <;> rw [d] <;> grind
  intro l k level curve
  exact Box.compare A B C' o det level (by rw [raw_eq]; exact curve)

theorem sorted (r : Rational x) (s : Rational y) (t : Rational z)
    (h : Det (join x y) z) (u : 0 ≤ x.a.c) (v : x.a.c ≤ y.a.c) (w : y.a.c ≤ z.a.c) :
    Estimate x y z := by
  obtain ⟨a,i⟩ := r.lattice.coords
  obtain ⟨b,j⟩ := s.lattice.coords
  obtain ⟨c,k⟩ := t.lattice.coords
  have p := prim i j k h
  have q := prim j k i h.turn
  have m := prim i k j (by rw [add_comm]; exact h.turn.turn)
  have e := i.1
  have f := j.1
  have g := k.1
  have l : 0 ≤ a.q := Rat.intCast_le_intCast.mp (by grind)
  have d : a.q ≤ b.q := Rat.intCast_le_intCast.mp (by grind)
  have y' : b.q ≤ c.q := Rat.intCast_le_intCast.mp (by grind)
  by_cases small : a.q ≤ 1
  · have one : a.q = 1 ∨ b.q = 1 := by
      by_cases l' : a.q = 1
      · exact Or.inl l'
      have z' : a.q = 0 := by omega
      obtain ⟨x,y,h⟩ := p
      rw [z',Int.zero_mul,Int.zero_add] at h
      have := unit_factor h
      omega
    have a1 := Rat.intCast_le_intCast.mpr small
    have ch := small_cap h r s t (by grind)
    intro l' k' hl hk
    have u1 : Product x y z = 0 := by
      unfold Product; rw [e,f]; rcases one with a|b
      · rw [a]; grind
      · rw [b]; grind
    exact .trivial (Rat.intCast_inj.mp (by grind)) (Rat.intCast_inj.mp (by grind))
  have p' := diff p (by omega)
  have q' := diff q (by omega)
  by_cases two : a.q = 2
  · rw [two] at p m e
    have ob := odd p
    have oc := odd m
    by_cases three : b.q = 3
    · rw [three] at f
      obtain ⟨n,ex,eq⟩ := family r s t (by grind) (by grind) h
      have z5 := Rat.intCast_le_intCast.mpr (show 5 ≤ c.q by omega)
      have hn : n ≠ 0 := by
        intro j; subst n
        have := mul_nonneg (show 0 ≤ z.a.c-1 by grind) (show 0 ≤ z.a.c+1 by grind)
        have := mul_pos (show 0 < z.a.c-1 by grind) (show 0 < z.a.c+1 by grind)
        grind
      intro L K' hl hk
      unfold Product at hl
      rw [ex] at hl
      have level : 576*L = (2^2-1)*(3^2-1)*((6*n+1)^2-1) := by
        apply Rat.intCast_inj.mp; grind
      have eq' : K' = 132*n^2+84*n := Rat.intCast_inj.mp (by grind)
      exact .family n 84 0 hn level (by decide) (by decide) (by omega)
    have := Rat.intCast_le_intCast.mpr (show 5 ≤ b.q by omega)
    have := Rat.intCast_le_intCast.mpr (show 7 ≤ c.q by omega)
    exact general_case r s t h (Or.inr (by grind))
  have := Rat.intCast_le_intCast.mpr (show 3 ≤ a.q by omega)
  have := Rat.intCast_le_intCast.mpr (show 4 ≤ b.q by omega)
  have := Rat.intCast_le_intCast.mpr (show 5 ≤ c.q by omega)
  exact general_case r s t h (Or.inl (by grind))

theorem ordered_first (r : Rational x) (s : Rational y) (t : Rational z)
    (h : Det (join x y) z) (u : 0 ≤ x.a.c) (v : x.a.c ≤ y.a.c)
    (w : x.a.c ≤ z.a.c) : Estimate x y z := by
  by_cases e : y.a.c ≤ z.a.c
  · exact sorted r s t h u v e
  have g : Det (join x z) y := by rw [add_comm]; exact h.turn.turn
  have k := sorted r t s g u w (by grind)
  exact k.turn.swap

theorem nonnegative (r : Rational x) (s : Rational y) (t : Rational z)
    (h : Det (join x y) z) (u : 0 ≤ x.a.c) (v : 0 ≤ y.a.c)
    (w : 0 ≤ z.a.c) : Estimate x y z := by
  by_cases e : x.a.c ≤ y.a.c ∧ x.a.c ≤ z.a.c
  · exact ordered_first r s t h u e.1 e.2
  by_cases f : y.a.c ≤ z.a.c
  · exact (ordered_first s t r h.turn v f (by grind)).turn
  exact (ordered_first t r s h.turn.turn w (by grind) (by grind)).turn.turn

theorem Det.sign (h : Det (join x y) z) : Det (join (N x) y) z := by
  unfold Det at *
  rw [add_N,pair_N]
  simp only [neg]; grind

theorem two_nonneg (r : Rational x) (s : Rational y) (t : Rational z)
    (h : Det (join x y) z) (v : 0 ≤ y.a.c) (w : 0 ≤ z.a.c) : Estimate x y z := by
  by_cases e : 0 ≤ x.a.c
  · exact nonnegative r s t h e v w
  exact (nonnegative r.negative s t h.sign
    (by simp only [N,Exceptional.minus,neg]; grind) v w).sign

theorem one_nonneg (r : Rational x) (s : Rational y) (t : Rational z)
    (h : Det (join x y) z) (w : 0 ≤ z.a.c) : Estimate x y z := by
  by_cases e : 0 ≤ x.a.c
  · exact (two_nonneg s t r h.turn w e).turn
  exact (two_nonneg s t r.negative h.sign.turn w
    (by simp only [N,Exceptional.minus,neg]; grind)).turn.sign

theorem estimate (r : Rational x) (s : Rational y) (t : Rational z)
    (h : Det (join x y) z) : Estimate x y z := by
  by_cases e : 0 ≤ x.a.c
  · exact (one_nonneg s t r h.turn e).turn
  exact (one_nonneg s t r.negative h.sign.turn
    (by simp only [N,Exceptional.minus,neg]; grind)).turn.sign

theorem computed_cap (r : Rational x) (s : Rational y) (t : Rational z)
    (h : Det (join x y) z) :
    ∃ l k : Int, 576*(l:Rat) = Product x y z ∧ (k:Rat) = K (join x y) z ∧ Cap l k := by
  obtain ⟨a,u⟩ := r.lattice.coords
  obtain ⟨b,v⟩ := s.lattice.coords
  obtain ⟨c,w⟩ := t.lattice.coords
  obtain ⟨k,e⟩ := (r.lattice.sum s.lattice).closed t.lattice
  obtain ⟨l,g⟩ := Connector.triple_exact (prim u v w h) (prim v w u h.turn) (prim w u v h.turn.turn)
  have f : 576*(l:Rat) = Product x y z := by
    have := congrArg (fun z : Int => (z:Rat)) g
    unfold Product
    rw [u.1,v.1,w.1]
    grind
  exact ⟨l,k,f,e,estimate r s t h l k f e⟩

end Jones.Arborescent.Raw
