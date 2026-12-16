import Proofs.ConwayAnnulus

/-!
Independent connected-coefficient evaluation in the tensor model.
This recursion reads only the three winding numbers at each vertex.
It never reads the local score, the path count, or any Jones data.
-/
namespace Jones.Arborescent.LMO
open Lean.Grind Lean.Grind.OrderedRing Tree Tensor Connector Assembly

def block (v : Vertex) : Rat :=
  if v.a = 0 ∨ v.b = 0 ∨ v.c = 0 then 0 else
    (model 0).value 0 ((v.a:Rat)*v.b*v.c) [v.a,v.b,v.c]

theorem block_eq {v : Vertex} (h : v.Valid) : block v = v.l := by
  have t := congrArg (fun u : Int => (u:Rat)) h.level
  unfold block
  split
  next e =>
    obtain ⟨i,j,k⟩ := h.zero
    rcases e with u|u|u
    · rw [(i u).1] at t; grind
    · rw [(j u).1] at t; grind
    · rw [(k u).1] at t; grind
  next e =>
    have a : (v.a:Rat) ≠ 0 := by
      intro h; have := Rat.intCast_inj.mp (h.trans (show (0:Rat) = ((0:Int):Rat) by decide +kernel)); omega
    have b : (v.b:Rat) ≠ 0 := by
      intro h; have := Rat.intCast_inj.mp (h.trans (show (0:Rat) = ((0:Int):Rat) by decide +kernel)); omega
    have c : (v.c:Rat) ≠ 0 := by
      intro h; have := Rat.intCast_inj.mp (h.trans (show (0:Rat) = ((0:Int):Rat) by decide +kernel)); omega
    rw [seifert _ _ _ _ _ _ a b c rfl]
    grind

structure Pair where
  alex : Rat
  connected : Rat

/-- Splice the left branch into the rationally capped vertex.
The new index facing the right branch has an extra winding-square
term. Then splice the right branch. -/
def branches : Branch → Pair
  | .leaf => ⟨0,0⟩
  | .node v l r =>
    let x := branches l
    let y := branches r
    let mid := spliceL (block v) x.connected (annulus v.c v.a) x.alex
    let step := annulus v.a v.b + (v.a:Rat)^2*x.alex
    ⟨annulus v.b v.c + (v.c:Rat)^2*x.alex + (v.b:Rat)^2*y.alex,
      spliceL mid y.connected step y.alex⟩

theorem branches_eq {x : Branch} (h : x.valid) :
    (branches x).alex = (x.index:Rat) ∧ (branches x).connected = (x.tally.level:Rat) := by
  induction x with
  | leaf => constructor <;> decide +kernel
  | node v l r i j =>
    obtain ⟨u,k,m,_,_⟩ := h
    obtain ⟨A,B,C⟩ := u.zero
    have a := annulus_eq u.hb u.hc (fun e => (B e).1) (fun e => (C e).2) u.hA
    have b := annulus_eq u.hc u.ha (fun e => (C e).1) (fun e => (A e).2) u.hB
    have c := annulus_eq u.ha u.hb (fun e => (A e).1) (fun e => (B e).2) u.hC
    obtain ⟨d,f⟩ := i k
    obtain ⟨g,p⟩ := j m
    simp only [branches,block_eq u,a,b,c,d,f,g,p,Branch.index,Vertex.out,
      Branch.tally,Score.add,Score.paths,Vertex.across]
    rw [(splice _ _ _ _).1,(splice _ _ _ _).1]
    grind

def connected : Presentation → Rat
  | .empty => 0
  | .single v => block v
  | .split l r =>
    spliceL (branches l).connected (branches r).connected (branches l).alex (branches r).alex
  | .sum x y => connected x + connected y

theorem connected_eq {x : Presentation} (h : x.valid) : connected x = (x.score.level:Rat) := by
  induction x with
  | empty => decide +kernel
  | single v => exact block_eq h.1
  | split l r =>
    obtain ⟨a,b⟩ := branches_eq h.1
    obtain ⟨c,d⟩ := branches_eq h.2.1
    simp only [connected,a,b,c,d,Presentation.score,Branch.close,Score.add,Score.paths]
    rw [(splice _ _ _ _).1]; grind
  | sum l r i j => rw [connected,i h.1,j h.2]; simp [Presentation.score,Score.add]

/-- Comparison from the two separate computations, retaining the
source expression, the marked picture and the equality condition. -/
theorem comparison {x y : Raw.Expr} {w : Int} {v : Raw.Laurent.Poly}
    (ρ : Raw.Marks) (s t : V) (r : Raw.Laurent.Represents x y w v)
    (u : V.UnitVal (Raw.Laurent.value v)) :
    ∃ b, ∃ p : Picture b, Raw.Trace ρ x y p ∧
      connected b = (b.score.level:Rat) ∧ 0 ≤ b.score.level ∧
      48*connected b ≤ (Raw.Laurent.curvature v:Rat) ∧
      (Raw.Laurent.curvature v:Rat) ≤ 288*connected b ∧
      ((Raw.Laurent.curvature v:Rat) = 48*connected b → sharp b) ∧
      ∃ c, p.Words s t c ∧ 2*(c:Rat) ≤ 63*connected b ∧
        24*c ≤ 5*Raw.Laurent.curvature v := by
  obtain ⟨b,p,h,_,l,j,k,_,_,e,c,g,i,f,_⟩ := r.bounds u ρ s t
  have T := connected_eq (p.draw s t).1.valid
  refine ⟨b,p,h,T,l,?_,?_,?_,c,g,?_,f⟩
  · rw [T]; simpa using Rat.intCast_le_intCast.mpr j
  · rw [T]; simpa using Rat.intCast_le_intCast.mpr k
  · rw [T]; intro a; exact e (Rat.intCast_inj.mp (by simpa using a))
  · rw [T]; simpa using Rat.intCast_le_intCast.mpr i

theorem finite_connected (n : Int) :
    ∃ L : List (List Catalogue.Piece), ∀ {x : Presentation} (p : Picture x),
      connected x ≤ n → Catalogue.forest p ∈ L := by
  obtain ⟨L,h⟩ := Catalogue.finite_level n
  refine ⟨L,?_⟩
  intro x p u
  rw [connected_eq (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid] at u
  exact h p (Rat.intCast_le_intCast.mp u)

end Jones.Arborescent.LMO
