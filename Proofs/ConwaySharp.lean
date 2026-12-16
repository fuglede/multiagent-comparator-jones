import Proofs.ConwayConnected
import Proofs.ConwayExact

/-!
Sharpness from actual expressions. Lower equality uses the signed
2,3,5 triple. For upper equality use any nonempty list of hands of
the 2,3 tangle in Section 8, not a finite list of test diagrams.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Examples
open Tree Connector Assembly

def twists (b : Bool) : Nat → Expr → Expr
  | 0, x => x
  | n+1, x => Moves.step b (twists b n x)

def turn3 (x : Expr) := Expr.turn (.turn (.turn x))
def left := Expr.turn (twists false 2 .flat)
def right := turn3 (twists true 3 .flat)
def fifth := turn3 (twists true 5 .flat)
def lower := Expr.sum left right
def hand : Bool → Expr
  | false => twists true 6 (turn3 lower)
  | true => twists false 6 (.turn (.sum (turn3 (twists true 2 .flat))
      (.turn (twists false 3 .flat))))
def partner := turn3 (hand false)

theorem low :
    Det lower.col fifth.col ∧ K lower.col fifth.col = 48 ∧ lower.cost+fifth.cost = 10 := by
  unfold Det; decide +kernel

structure Good (x : Expr) (n : Int) : Prop where
  regular : Tidy x
  node : ¬ x.box
  slope : x.vec = ⟨1,0⟩
  index : Index x.col n
  flat : Phase (pair x.col I)
  length : (x.cost:Int) = 11*n

theorem single (b : Bool) : Good (hand b) 1 := by
  cases b <;> constructor
  all_goals first
    | (simp only [hand,lower,left,right,turn3,twists,Moves.step,Tidy,Expr.box,Big]; decide +kernel)
    | (unfold Index; decide +kernel)
    | (unfold Phase; decide +kernel)
    | decide +kernel

variable {x y : Expr} {n m : Int}

theorem Good.atH (p : Good x n) : At x.col ⟨1,0⟩ := p.slope ▸ x.atVec

theorem Good.join (p : Good x n) (q : Good y m) : Good (.sum x y) (n+m) := by
  refine ⟨⟨p.regular,q.regular,fun a => (p.node a).elim,fun b => (q.node b).elim⟩,
    fun a => a,?_,?_,?_,?_⟩
  · rw [Expr.vec,p.slope,q.slope]; decide
  · have i := p.index
    have j := q.index
    unfold Index at *
    rw [Expr.col,f_join,p.atH.1,q.atH.1]; grind
  · rw [Expr.col,inf_product]; exact p.flat.mul' q.flat
  · rw [Expr.cost,Int.natCast_add,p.length,q.length]; omega

def series (b : Bool) : List Bool → Expr
  | [] => hand b
  | c::cs => .sum (hand c) (series b cs)

theorem good (b : Bool) (cs : List Bool) : Good (series b cs) (cs.length+1) := by
  induction cs with
  | nil => exact single _
  | cons c cs i =>
    have t := (single c).join i
    rw [List.length_cons,Int.natCast_add]
    rw [show (cs.length:Int)+↑(1:Nat)+1=1+((cs.length:Int)+1) by omega]
    exact t

theorem end_data :
    Tidy partner ∧ ¬partner.box ∧ partner.vec = ⟨0,1⟩ ∧ Index partner.col 1 ∧
    Phase (pair partner.col H) ∧ partner.cost = 11 := by
  have t := single false
  exact ⟨t.regular,t.node,by decide +kernel,by unfold Index; decide +kernel,
    by unfold Phase; decide +kernel,by decide⟩

theorem partner_match : Matches partner.col I := by
  have u := partner.atVec
  rw [end_data.2.2.1] at u
  exact ⟨u.1,u.2⟩

theorem Good.matchH (p : Good x n) : Matches x.col H := ⟨p.atH.1,p.atH.2⟩

theorem Good.paired (p : Good x n) : Det x.col partner.col ∧ K x.col partner.col = 288*n := by
  have j := end_data.2.2.2.1
  have h : Det x.col partner.col := p.matchH.flip.det partner_match.flip
    (by unfold Det; decide +kernel)
  have f := cut p.matchH partner_match rationalH rationalI h
  have t := p.index
  unfold Index at t j
  have g : K x.col I = 0 := p.flat.2
  have k : K H partner.col = 0 := (K_symm _ _).trans end_data.2.2.2.2.1.2
  rw [g,k,t,j] at f
  exact ⟨h,by grind⟩

theorem quiet {b : Branch} {o : Option Slot} (p : Plan b o) (k : (b.tally.curvature:Rat) = 0) :
    b.tally.level = 0 := by
  have E := Rat.intCast_inj.mp (k.trans (show (0:Rat) = ((0:Int):Rat) by decide +kernel))
  have g := b.budget (branch_valid b (p.draw ⟨0,0⟩ ⟨0,0⟩).1)
  obtain ⟨_,_,⟨a,c,_⟩,_⟩ := g
  omega

theorem same_index {z : C} (p : Index z m) (q : Index z n) : m = n := by
  unfold Index at *
  apply Rat.intCast_inj.mp; grind

theorem Good.upper (p : Good x n) (ρ : Marks) :
    ∃ b, ∃ d : Picture b, Trace ρ x partner d ∧ LMO.connected b = (n:Rat) ∧
      b.score.curvature = 288*n ∧ K x.col partner.col = (b.score.curvature:Rat) := by
  have h := p.paired.1
  obtain ⟨r,s,e,l,v,_⟩ := end_data
  obtain ⟨g,b,o,P,u,X,G,j,k⟩ := produce x (side ρ false) p.regular rationalI
    (partner_match.atCol partner.atVec) ((Matches.same _).det partner_match h)
  obtain ⟨f,c,t,Q,w,Y,F,i,m⟩ := produce partner (side ρ true) r rationalH
    (p.matchH.atCol x.atVec) ((Matches.same _).det p.matchH h.symm)
  have L := quiet P (k.trans p.flat.2)
  have R := quiet Q (m.trans v.2)
  have Ib := same_index j p.index
  have Ic := same_index i l
  have Kb := Rat.intCast_inj.mp ((k.trans p.flat.2).trans
    (show (0:Rat) = ((0:Int):Rat) by decide +kernel))
  have Kc := Rat.intCast_inj.mp ((m.trans v.2).trans
    (show (0:Rat) = ((0:Int):Rat) by decide +kernel))
  cases o with
  | none => exact (p.node (X rfl)).elim
  | some A =>
    cases t with
    | none => exact (s (Y rfl)).elim
    | some B' =>
      obtain ⟨edge,a,d⟩ := G.edge F (ρ [])
      let W := Picture.split P edge Q
      have E := LMO.connected_eq (W.draw ⟨0,0⟩ ⟨0,0⟩).1.valid
      refine ⟨_,W,.edge u w a d,?_,?_,?_⟩
      · rw [E]; simp [Presentation.score,Branch.close,Score.add,Score.paths,L,R,Ib,Ic]
      · simp [Presentation.score,Branch.close,Score.add,Score.paths,Kb,Kc,Ib,Ic]
      · rw [p.paired.2]
        simp [Presentation.score,Branch.close,Score.add,Score.paths,Kb,Kc,Ib,Ic]

theorem lower_sharp (ρ : Marks) :
    ∃ b, ∃ p : Picture b, Trace ρ lower fifth p ∧ LMO.connected b = 1 ∧
      b.score.curvature = 48 ∧ sharp b ∧ b.score.cost = 10 := by
  obtain ⟨n,u⟩ := local_score (Expr.rational (d:=left) trivial) (Expr.rational (d:=right) trivial)
    (Expr.rational (d:=fifth) trivial) low.1 fifth.atVec left.atVec right.atVec
  obtain ⟨f,A,B',C'⟩ := frame ((fifth.atVec.unit (left.atVec.sum right.atVec)).mp low.1.symm) u
  let p := Picture.single f (show (2:Int) ≤ 5 by decide) (show (2:Int) ≤ 2 by decide)
    (show (2:Int) ≤ 3 by decide)
  have e := LMO.connected_eq (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid
  have k : n = 48 := Rat.intCast_inj.mp (u.curve.trans (low.2.1.trans
    (show (48:Rat) = ((48:Int):Rat) by decide +kernel)))
  refine ⟨_,p,.triple trivial trivial trivial A B' C',?_,k,⟨?_,k⟩,?_⟩
  · rw [e]; change ((1:Int):Rat) = 1; decide +kernel
  · change (5 = (2:Int) ∨ (2:Int) = 2 ∨ (3:Int) = 2) ∧ _
    exact ⟨.inr (.inl rfl),.inr (.inr rfl),.inl rfl⟩
  · rfl

end Examples

end Jones.Arborescent.Raw
