import Proofs.ConwayProduce

/-!
Close two plans at the edge exposed by re-rooting. The trace retains
the input, each simplification and the association of the final plan
and its edge matrices to the resulting reduced expressions.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

open Tree Connector Assembly

inductive Trace : Marks → Expr → Expr → {t : Presentation} → Picture t → Prop
  | root {ρ x y a b t} {p : Picture t} :
      Root x y a b → Trace ρ a b p → Trace ρ x y p
  | wind {ρ} {x y z d : Expr} {t} {p : Picture t} :
      z.box → z.vec.q.natAbs = 1 → Wind (z.vec.p*z.vec.q) x d →
      Trace ρ d y p → Trace ρ (.sum x y) z p
  | split {ρ} {x y z : Expr} {s t} {p : Picture s} {q : Picture t} :
      z.box → z.vec.q = 0 →
      Trace (side ρ false) x infBox p → Trace (side ρ true) y infBox q →
      Trace ρ (.sum x y) z (.sum p q)
  | base {ρ} {x y : Expr} : x.box → y.box → V.UnitVal (x.vec.pair y.vec) → Trace ρ x y .empty
  | triple {ρ} {x y z : Expr} {v} {f : Frame v} {a b c} :
      x.box → y.box → z.box → f.a.x = orient z.vec → f.b.x = orient x.vec →
      f.c.x = orient y.vec → Trace ρ (.sum x y) z (.single f a b c)
  | edge {ρ x y g h b c s t} {p : Plan b (some s)} {q : Plan c (some t)} {e : Edge s t} :
      Built (side ρ false) x g p → Built (side ρ true) y h q →
      e.g = g.adj.mul h → e.r = ρ [] → Trace ρ x y (.split p e q)

def Assembled (ρ : Marks) (x y : Expr) :=
  ∃ t, ∃ p : Picture t, Trace ρ x y p ∧ (t.score.curvature:Rat) = K x.col y.col

variable {x y z a b : Expr} {ρ : Marks}

theorem Root.bring (r : Root x y a b) (h : Assembled ρ a b) : Assembled ρ x y := by
  obtain ⟨t,p,j,k⟩ := h
  exact ⟨t,p,.root r j,by rw [k,K,K,r.sound.1]⟩

theorem Root.det (r : Root x y a b) (h : Det x.col y.col) : Det a.col b.col := by
  unfold Det at *
  rwa [← r.sound.1]

theorem on_edge (X : ¬ x.box) (Y : ¬ y.box) (u : Tidy x) (v : Tidy y)
    (h : Det x.col y.col) (ρ : Marks) : Assembled ρ x y := by
  obtain ⟨z,r,m⟩ := cap_exists x.lattice y.lattice h
  obtain ⟨w,s,n⟩ := cap_exists y.lattice x.lattice h.symm
  obtain ⟨g,b,o,p,P,L,G,i,k⟩ := produce x (side ρ false) u s
    (n.atCol y.atVec) ((Matches.same _).det n h)
  obtain ⟨j,c,t,q,Q,R,J',l,f⟩ := produce y (side ρ true) v r
    (m.atCol x.atVec) ((Matches.same _).det m h.symm)
  cases o with
  | none => exact False.elim (X (L rfl))
  | some A =>
    cases t with
    | none => exact False.elim (Y (R rfl))
    | some B' =>
      obtain ⟨e,a,d⟩ := G.edge J' (ρ [])
      refine ⟨_,.split p e q,.edge P Q a d,?_⟩
      have e' := cut m n r s h
      rw [← k,K_symm z,← f] at e'
      unfold Index at i l
      simp only [Presentation.score,Branch.close,Score.add,Score.paths]
      grind

theorem terminal (e : EndForm x y) (h : Det x.col y.col) (ρ : Marks) : Assembled ρ x y := by
  cases e with
  | two i j =>
    exact ⟨_,.empty,.base i j ((x.atVec.unit y.atVec).mp h),
      by rw [rational_cap (Expr.rational i) (Expr.rational j) h]; decide +kernel⟩
  | @three a b _ i j k X Y Z =>
    obtain ⟨l,u⟩ := local_score (Expr.rational i) (Expr.rational j) (Expr.rational k)
      h y.atVec a.atVec b.atVec
    obtain ⟨f,A,B',C'⟩ := frame ((y.atVec.unit (a.atVec.sum b.atVec)).mp h.symm) u
    have big {d : Expr} (p : Big d) : 2 ≤ (orient d.vec).q := by
      rw [integral_sign]; exact Int.ofNat_le.mpr p
    exact ⟨_,.single f (big Z) (big X) (big Y),.triple i j k A B' C',u.curve⟩
  | edge r s t u => exact on_edge r s t u h ρ

theorem assemble (x y : Expr) (ρ : Marks) (h : Det x.col y.col) : Assembled ρ x y := by
  rcases expose x y with ⟨a,b,z,r,i,j⟩ | ⟨a,b,r,e⟩
  · apply r.bring
    have t := r.det h
    have sz : x.forks+y.forks = a.forks+b.forks+1+z.forks := r.sound.2
    unfold Big at j
    by_cases q : z.vec.q = 0
    · obtain ⟨m,n,f⟩ := separate (x:=a) (y:=b) i q t
      obtain ⟨s,p,g,v⟩ := assemble a infBox (side ρ false) m
      obtain ⟨u,l,k,w⟩ := assemble b infBox (side ρ true) n
      refine ⟨_,.sum p l,.split i q g k,?_⟩
      simp only [Expr.col,Presentation.score,Score.add,f,← v,← w]; grind
    · have l : z.vec.q.natAbs = 1 := by omega
      obtain ⟨d,w,m,f⟩ := absorb (x:=a) (y:=b) i l t
      obtain ⟨u,p,g,v⟩ := assemble d b ρ m
      exact ⟨u,p,.wind i l w g,by rw [v,Expr.col,f]⟩
  · exact r.bring (terminal e (r.det h) ρ)
termination_by x.forks+y.forks
decreasing_by
  all_goals first | (simp only [infBox,Expr.forks]; omega) | (rw [w.forks]; omega)

theorem crossing (x y : Expr) (ρ : Marks) (s t : V) (h : Det x.col y.col) :
    ∃ b, ∃ p : Picture b, Trace ρ x y p ∧ (b.score.curvature:Rat) = K x.col y.col ∧
      b.score.Bounds ∧ (b.score.level = 0 ↔ b.trivial) ∧ (b.score.level = 1 → first b) ∧
      (b.score.curvature = 48*b.score.level → sharp b) ∧
      ∃ c, p.Words s t c ∧ 2*c ≤ 63*b.score.level ∧ 24*c ≤ 5*b.score.curvature ∧
        (24*c = 5*b.score.curvature → sharp b) := by
  obtain ⟨b,p,r,e⟩ := assemble x y ρ h
  obtain ⟨a,u,v,_,f,j⟩ := Assembly.main s t p
  exact ⟨b,p,r,e,a,u,v,f,j⟩

end Jones.Arborescent.Raw
