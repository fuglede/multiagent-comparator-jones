import Proofs.ConwaySharp

/-!
Show that coefficient lists in t exist. A grading-compatible framing
always exists, and all such choices have the same curvature. Choosing
the oriented writhe of a diagram is a separate geometric operation.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Laurent
open Assembly Tree

def readT : Poly → Poly
  | [] => []
  | (a,k)::p => (a,-(k/4))::readT p

theorem read_back (p : Poly) (h : Support p 0) : substitute (readT p) = p := by
  induction p with
  | nil => rfl
  | cons v p i =>
    obtain ⟨a,k⟩ := v
    have e : (k-0)%4 = 0 := h (a,k) (by simp)
    rw [readT,substitute,i (fun w u => h w (by simp [u])),show -4 * -(k/4) = k by omega]

theorem framed (p : Poly) (r w a : Int) (h : Support p r) (u : (r-3*w)%4 = 0) :
    Support (times a (-3*w) p) 0 := by
  induction p with
  | nil => simp [Support,times]
  | cons v p i =>
    obtain ⟨b,k⟩ := v
    have e : (k-r)%4 = 0 := h (b,k) (by simp)
    intro l t
    rw [times] at t
    rcases List.mem_cons.mp t with t|t
    · subst l; dsimp; omega
    exact i (fun m j => h m (by simp [j])) _ t

theorem expansion (x y : Expr) :
    ∃ r : Int, ∀ w : Int, (r-3*w)%4 = 0 → Represents x y w (readT (jones x y w)) := by
  obtain ⟨r,_,g⟩ := closure x y
  refine ⟨r,fun w u n => ?_⟩
  unfold jones
  rw [read_back _ (framed _ r w _ g.ok u)]

theorem available (x y : Expr) : ∃ w v, Represents x y w v := by
  obtain ⟨r,h⟩ := expansion x y
  exact ⟨-r,_,h _ (by omega)⟩

variable {x y : Expr} {w : Int} {v : Poly}

theorem Represents.unit (r : Represents x y w v) (u : Det x.col y.col) : V.UnitVal (value v) := by
  have t := r.invariants.1
  unfold Det at u
  have e : (value v:Rat) = ((1:Int):Rat) ∨ (value v:Rat) = ((-1:Int):Rat) := by grind
  exact e.imp Rat.intCast_inj.mp Rat.intCast_inj.mp

theorem Represents.independent {w' : Int} {v' : Poly}
    (r : Represents x y w v) (s : Represents x y w' v') :
    curvature v = curvature v' ∧ (value v = value v' ∨ value v = -value v') := by
  have a := r.invariants.1
  have b := s.invariants.1
  refine ⟨Rat.intCast_inj.mp (r.invariants.2.symm.trans s.invariants.2),?_⟩
  have e : (value v:Rat) = (value v':Rat) ∨ (value v:Rat) = ((-value v':Int):Rat) := by grind
  exact e.imp Rat.intCast_inj.mp Rat.intCast_inj.mp

theorem raw_comparison (x y : Expr) (h : Det x.col y.col) (ρ : Marks) (s t : V) :
    ∃ w v, Represents x y w v ∧ V.UnitVal (value v) ∧ (curvature v:Rat) = K x.col y.col ∧
    ∃ b, ∃ p : Picture b, Trace ρ x y p ∧ LMO.connected b = (b.score.level:Rat) ∧
      0 ≤ b.score.level ∧ 48*LMO.connected b ≤ (curvature v:Rat) ∧
      (curvature v:Rat) ≤ 288*LMO.connected b ∧
      ((curvature v:Rat) = 48*LMO.connected b → Connector.sharp b) ∧
      ∃ c, p.Words s t c ∧ 2*(c:Rat) ≤ 63*LMO.connected b ∧ 24*c ≤ 5*curvature v := by
  obtain ⟨w,v,r⟩ := available x y
  exact ⟨w,v,r,r.unit h,r.invariants.2.symm,LMO.comparison ρ s t r (r.unit h)⟩

end Laurent

end Jones.Arborescent.Raw
