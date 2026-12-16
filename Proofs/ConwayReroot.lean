import Proofs.ConwayRawDetect

/-!
Expose a reducible rational leaf anywhere in the input, or find an
internal edge of a reduced tree, or a terminal triple or rational pair.
Re-rooting keeps cyclic order. No numerical score is used in this step.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

def Expr.forks : Expr → Nat
  | .flat => 0
  | .turn d | .down d | .back d => d.forks
  | .sum x y => x.forks+y.forks+1

def Big (d : Expr) := 2 ≤ d.vec.q.natAbs

def Tidy : Expr → Prop
  | .flat => True
  | .turn d | .down d | .back d => Tidy d
  | .sum x y => Tidy x ∧ Tidy y ∧ (x.box → Big x) ∧ (y.box → Big y)

inductive Root : Expr → Expr → Expr → Expr → Prop
  | same {x y} : Root x y x y
  | swap {x y} : Root x y y x
  | cycle {x y z} : Root (.sum x y) z (.sum y z) x
  | turn {x y} : Root (.turn x) y x (.turn y)
  | down {x y} : Root (.down x) y x (.down y)
  | back {x y} : Root (.back x) y x (.back y)
  | thenDo {x y a b c d} : Root x y a b → Root a b c d → Root x y c d

variable {x y a b c d z : Expr}

theorem Root.sound (p : Root x y a b) :
    pair x.col y.col = pair a.col b.col ∧ x.forks+y.forks = a.forks+b.forks := by
  induction p with
  | same => exact ⟨rfl,rfl⟩
  | swap => exact ⟨commute _ _,Nat.add_comm _ _⟩
  | cycle =>
    simp only [Expr.forks,Expr.col]
    exact ⟨by rw [slide,commute],by omega⟩
  | turn => exact ⟨pair_S _ _,rfl⟩
  | down => exact ⟨pair_D _ _,rfl⟩
  | back => exact ⟨pair_B _ _,rfl⟩
  | thenDo _ _ h g => exact ⟨h.1.trans g.1,h.2.trans g.2⟩

def Loose (x y : Expr) :=
  ∃ a b z, Root x y (.sum a b) z ∧ z.box ∧ ¬ Big z

theorem Root.loose (p : Root x y a b) (h : Loose a b) : Loose x y := by
  obtain ⟨i,j,k,r,g,l⟩ := h
  exact ⟨i,j,k,p.thenDo r,g,l⟩

theorem clean (h : ¬ Loose x y) : Tidy x := by
  induction x generalizing y with
  | flat => trivial
  | turn x i => exact i (y := .turn y) (fun k => h (Root.turn.loose k))
  | down x i => exact i (y := .down y) (fun k => h (Root.down.loose k))
  | back x i => exact i (y := .back y) (fun k => h (Root.back.loose k))
  | sum a b i j =>
    have u : Root (.sum a b) y (.sum b y) a := .cycle
    have v : Root (.sum a b) y (.sum y a) b := u.thenDo .cycle
    refine ⟨i (y := .sum b y) (fun k => h ((u.thenDo .swap).loose k)),
      j (y := .sum y a) (fun k => h ((v.thenDo .swap).loose k)),?_,?_⟩
    · intro t; exact Classical.byContradiction (fun g => h ⟨_,_,_,u,t,g⟩)
    · intro t; exact Classical.byContradiction (fun g => h ⟨_,_,_,v,t,g⟩)

inductive EndForm : Expr → Expr → Prop
  | two {x y : Expr} : x.box → y.box → EndForm x y
  | three {x y z : Expr} : x.box → y.box → z.box → Big x → Big y → Big z → EndForm (.sum x y) z
  | edge {x y : Expr} : ¬x.box → ¬y.box → Tidy x → Tidy y → EndForm x y

def Ready (x y : Expr) := ∃ a b, Root x y a b ∧ EndForm a b

theorem Root.ready (p : Root x y a b) (h : Ready a b) : Ready x y := by
  obtain ⟨i,j,r,g⟩ := h
  exact ⟨i,j,p.thenDo r,g⟩

theorem near_box (h : ¬Loose x y) (k : y.box) : Ready x y := by
  induction x generalizing y with
  | flat => exact ⟨_,_,.same,.two trivial k⟩
  | turn x i => exact Root.turn.ready (i (y := .turn y) (fun g => h (Root.turn.loose g)) k)
  | down x i => exact Root.down.ready (i (y := .down y) (fun g => h (Root.down.loose g)) k)
  | back x i => exact Root.back.ready (i (y := .back y) (fun g => h (Root.back.loose g)) k)
  | sum a b _ _ =>
    have u : Root (.sum a b) y (.sum b y) a := .cycle
    have v : Root (.sum a b) y (.sum y a) b := u.thenDo .cycle
    by_cases A : a.box
    · by_cases B' : b.box
      · have t := clean h
        rw [Tidy] at t
        exact ⟨_,_,.same,.three A B' k (t.2.2.1 A) (t.2.2.2 B')
          (Classical.byContradiction fun g => h ⟨_,_,_,.same,k,g⟩)⟩
      · exact ⟨_,_,v,.edge (fun m => m) B' (clean (fun g => h (v.loose g)))
          (clean (fun g => h ((v.thenDo .swap).loose g)))⟩
    · exact ⟨_,_,u,.edge (fun m => m) A (clean (fun g => h (u.loose g)))
        (clean (fun g => h ((u.thenDo .swap).loose g)))⟩

theorem expose (x y : Expr) : Loose x y ∨ Ready x y := by
  by_cases h : Loose x y
  · exact .inl h
  right
  have t : ¬Loose y x := fun k => h (Root.swap.loose k)
  by_cases a : x.box
  · exact Root.swap.ready (near_box t a)
  by_cases b : y.box
  · exact near_box h b
  exact ⟨_,_,.same,.edge a b (clean h) (clean t)⟩

end Jones.Arborescent.Raw
