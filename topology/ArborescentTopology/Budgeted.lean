import ArborescentTopology.Savings

/-!
# A reduction with simultaneous savings for every partial removal
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Extremal Redraw Assembly
open Trimming (Trim Cut)
namespace Budget

variable {x y z a b : Expr} {ρ : Marks} {s t : Forest} {A B C : Set Ball}
    {K L M : Set RoundThree} {i j k l : ℤ}

theorem no_savings (h : ¬ 0 < sphericalCount s) : Savings x y s := by
  intro _ _ _ _ _ _ i u v
  omega

theorem triple_savings {v : Tree.Vertex} {f : Frame v} (a : x.box) (b : y.box) (c : z.box)
    (e : f.a.x = Raw.orient z.vec) (g : f.b.x = Raw.orient x.vec)
    (k : f.c.x = Raw.orient y.vec) : Savings (.sum x y) z (.single v) := by
  intro A B K u w m i l r
  have v' := spherical_le (.single v)
  rw [components] at v'
  obtain ⟨_,t⟩ := spherical_pos.mp (show 0 < sphericalCount (.single v) by omega)
  have p := triple a b c e g k t
  obtain ⟨D,E,F,x,y,z,h⟩ := expose_sum u w
  obtain ⟨s,j,o⟩ := signed_triple x y z a b c e g k t
  rw [show i = 1 by omega,Expr.cost]
  exact ⟨_,_,collared_flat,Trimming.zero,
    .discard ⟨s,j,m.trans ((h.trans o).transport Three.round)⟩ Trimming.empty,by omega⟩

def Budgeted (ρ : Marks) (x y : Expr) :=
  ∃ (s : Forest) (p : Picture s), Trace ρ x y p ∧ Savings x y s

theorem bring (h : Root x y a b) (t : Budgeted ρ a b) : Budgeted ρ x y := by
  obtain ⟨s,p,k,l⟩ := t
  exact ⟨s,p,.root h k,l.root h⟩

theorem end_cost (e : EndForm x y) (d : Det x.col y.col) (ρ : Marks) : Budgeted ρ x y := by
  cases e with
  | two i j =>
    exact ⟨_,.empty,.base i j ((x.atVec.unit y.atVec).mp d),
      no_savings (fun n => by obtain ⟨i,_⟩ := spherical_pos.mp n;exact Empty.elim i)⟩
  | @three a b _ i j k X Y Z =>
    obtain ⟨_,u⟩ := local_score (Expr.rational i) (Expr.rational j) (Expr.rational k)
      d y.atVec a.atVec b.atVec
    obtain ⟨f,A,B,C⟩ := Raw.frame ((y.atVec.unit (a.atVec.sum b.atVec)).mp d.symm) u
    have big {v : Expr} (p : Big v) : 2 ≤ (Raw.orient v.vec).q := by
      rw [integral_sign]
      exact Int.ofNat_le.mpr p
    refine ⟨_,.single f (big Z) (big X) (big Y),.triple i j k A B C,?_⟩
    exact triple_savings i j k A B C
  | edge X Y u v =>
    obtain ⟨_,r,m⟩ := cap_exists x.lattice y.lattice d
    obtain ⟨_,s,n⟩ := cap_exists y.lattice x.lattice d.symm
    obtain ⟨g,b,o,p,P,L,G,_⟩ := produce x (Raw.side ρ false) u s
      (n.atCol y.atVec) ((Matches.same _).det n d)
    obtain ⟨j,c,t,q,Q,R,J,_⟩ := produce y (Raw.side ρ true) v r
      (m.atCol x.atVec) ((Matches.same _).det m d.symm)
    cases o with
    | none => exact (X (L rfl)).elim
    | some A =>
      cases t with
      | none => exact (Y (R rfl)).elim
      | some B =>
        obtain ⟨e,a,b⟩ := G.edge J (ρ [])
        exact ⟨_,.split p e q,.edge P Q a b,no_savings (fun n => by obtain ⟨_,u⟩ := spherical_pos.mp n;exact u)⟩

theorem budgeted (x y : Expr) (ρ : Marks) (h : Det x.col y.col) : Budgeted ρ x y := by
  rcases expose x y with ⟨a,b,z,r,i,j⟩|⟨a,b,r,e⟩
  · apply bring r
    have d := r.det h
    have k : x.forks+y.forks = a.forks+b.forks+1+z.forks := r.sound.2
    unfold Big at j
    by_cases q : z.vec.q = 0
    · obtain ⟨l,t,_⟩ := Raw.separate (x := a) (y := b) i q d
      obtain ⟨_,p,s,f⟩ := budgeted a infBox (Raw.side ρ false) l
      obtain ⟨_,u,v,g⟩ := budgeted b infBox (Raw.side ρ true) t
      refine ⟨_,.sum p u,.split i q s v,Savings.split i q f g⟩
    have p : z.vec.q.natAbs = 1 := by omega
    obtain ⟨c,u,v⟩ := absorb_cost i p a
    obtain ⟨_,w,t,f⟩ := budgeted c b ρ (trace_wind (y := b) i p u d).1
    refine ⟨_,w,.wind i p u t,Savings.wind i p u v f⟩
  exact bring r (end_cost e (r.det h) ρ)
termination_by x.forks+y.forks
decreasing_by
  all_goals first | (simp only [infBox,Expr.forks]; omega) | (rw [u.forks]; omega)

end Budget

end Jones.Arborescent.Pillow.Geometry.Direct
