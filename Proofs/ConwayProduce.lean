import Proofs.ConwayPorts

/-!
Each cut is capped by a rational representative constructed from the
opposite input. Every matrix, port, local score and plan in a branch
is obtained by induction. Cost estimates are applied only afterwards.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

open Tree Connector Assembly

def Produced (ρ : Marks) (x : Expr) (a : V) (z : C) :=
  ∃ g b o, ∃ p : Plan b o, Built ρ x g p ∧ (o = none → x.box) ∧ Ports x.vec a g o ∧
    Index x.col b.index ∧ (b.tally.curvature:Rat) = K x.col z

variable {x y : Expr} {z : C} {a : V} {ρ : Marks}

theorem shift_action (x : V) (n : Int) : (M.twist n).act x = x.shift n := by
  apply V.eq <;> simp only [M.act,M.twist,V.shift] <;> grind

theorem one_action (x : V) : M.one.act x = x := by
  apply V.eq <;> simp [M.act,M.one]

theorem produced_sum (r : Rational z) (u : At z a) (h : Det (join x.col y.col) z)
    (hx : x.box → Big x) (hy : y.box → Big y)
    (ix : ∀ {d : C}, Rational d → At d (y.vec.sum a) → Det x.col d →
      Produced (side ρ false) x (y.vec.sum a) d)
    (iy : ∀ {e : C}, Rational e → At e (x.vec.sum a) → Det y.col e →
      Produced (side ρ true) y (x.vec.sum a) e) :
    Produced ρ (.sum x y) a z := by
  have right : Det y.col (join x.col z) := by rw [add_comm]; exact h.turn.turn.symm
  obtain ⟨d,rd,md⟩ := cap_exists (y.lattice.sum r.lattice) x.lattice h.turn
  obtain ⟨e,re,me⟩ := cap_exists (x.lattice.sum r.lattice) y.lattice right.symm
  obtain ⟨g,b,o,p,P,L,G,i,k⟩ := ix rd (md.atCol (y.atVec.sum u)) ((Matches.same _).det md h.turn.symm)
  obtain ⟨j,c,t,q,Q,R,J',l,m⟩ := iy re (me.atCol (x.atVec.sum u)) ((Matches.same _).det me right)
  obtain ⟨v,rv,uv⟩ := cap_exists x.lattice (y.lattice.sum r.lattice) h.turn.symm
  obtain ⟨w,rw,uw⟩ := cap_exists y.lattice (x.lattice.sum r.lattice) right
  obtain ⟨n,U⟩ := local_score rv rw r ((uv.sum uw).det (Matches.same _) h)
    u (uv.atCol x.atVec) (uw.atCol y.atVec)
  obtain ⟨f,fa,fb,fc⟩ := frame ((u.unit (x.atVec.sum y.atVec)).mp h.symm) U
  have B : o = none → 2 ≤ f.b.x.q := by
    intro N
    have H := hx (L N)
    rw [fb,integral_sign]
    exact Int.ofNat_le.mpr H
  have C' : t = none → 2 ≤ f.c.x.q := by
    intro N
    have H := hy (R N)
    rw [fc,integral_sign]
    exact Int.ofNat_le.mpr H
  obtain ⟨left,A⟩ := G.link (by rw [fb]; exact signed _)
    (by rw [f.wb,fc,fa]; exact sum_sign (signed _) (signed _)) B (ρ [false])
  have comm : a.sum x.vec = x.vec.sum a := by
    apply V.eq <;> simp only [V.sum] <;> grind
  obtain ⟨rightLink,D'⟩ := J'.link (by rw [fc]; exact signed _)
    (by rw [f.wc,fa,fb,← comm]; exact sum_sign (signed _) (signed _)) C' (ρ [true])
  obtain ⟨idx,cur⟩ := node_score h r rv rw uv uw rd re md me U i l k m
  refine ⟨M.one,_,_,.node f p left q rightLink,.node fb fc P A Q D',by simp,?_,idx,cur⟩
  simp only [Ports,Expr.vec,show M.one.adj = M.one by rfl,one_action,fa,f.wa,fb,fc]
  exact ⟨by decide,sum_sign (signed _) (signed _),rev (signed _)⟩

theorem produce (x : Expr) (ρ : Marks) (s : Tidy x) (r : Rational z) (u : At z a)
    (h : Det x.col z) : Produced ρ x a z := by
  induction x generalizing ρ a z with
  | flat =>
    exact ⟨M.one,_,_,.leaf,.leaf,fun _ => trivial,trivial,
      by unfold Index; decide +kernel,
      by change (0:Rat) = K H z; rw [K_H r h]⟩
  | turn x ih =>
    have t : At (S z) (M.turn.act a) := by simp only [At,S,rotate,neg,M.act,M.turn] at u ⊢; grind
    have e : Det x.col (S z) := by
      unfold Det at h ⊢
      rw [← pair_S]
      exact h
    obtain ⟨g,b,o,p,P,L,G,i,k⟩ := ih ρ s r.rot t e
    refine ⟨_,_,_,p,.turn P,L,?_,?_,?_⟩
    · exact Ports.pre (h := M.turn) G (by decide)
    · simp only [Expr.col,Index,S,f_rotate]
      exact i
    · rw [k,Expr.col,K,K,pair_S]
  | down x ih =>
    have t : At (D z) (a.shift 1) := by simp only [At,D,twist,mul,add,V.shift] at u ⊢; grind
    have e : Det x.col (D z) := by
      unfold Det at h ⊢
      rw [← pair_D]
      exact h
    obtain ⟨g,b,o,p,P,L,G,i,k⟩ := ih ρ s r.down t e
    refine ⟨_,_,_,p,.down P,L,?_,?_,?_⟩
    · rw [Expr.vec,← shift_action]
      apply Ports.pre (h := M.twist 1) _ (by decide)
      rw [show (M.twist 1).adj = M.twist 1 by rfl,shift_action]; exact G
    · simp only [Expr.col,Index,f_D]
      exact i
    · rw [k,Expr.col,K,K,pair_D]
  | back x ih =>
    have t : At (B z) (a.shift (-1)) := by simp only [At,B,Exceptional.inverseTwist,mul,neg,add,V.shift] at u ⊢; grind
    have e : Det x.col (B z) := by
      unfold Det at h ⊢
      rw [← pair_B]
      exact h
    obtain ⟨g,b,o,p,P,L,G,i,k⟩ := ih ρ s r.back t e
    refine ⟨_,_,_,p,.back P,L,?_,?_,?_⟩
    · rw [Expr.vec,← shift_action]
      apply Ports.pre (h := M.twist (-1)) _ (by decide)
      rw [show (M.twist (-1)).adj = M.twist (-1) by rfl,shift_action]; exact G
    · simp only [Expr.col,Index,f_B]
      exact i
    · rw [k,Expr.col,K,K,pair_B]
  | sum x y i j =>
    rw [Tidy] at s
    apply produced_sum r u h s.2.2.1 s.2.2.2
    · exact fun a b c => i _ s.1 a b c
    · exact fun a b c => j _ s.2.1 a b c

end Jones.Arborescent.Raw
