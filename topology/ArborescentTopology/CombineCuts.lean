import ArborescentTopology.CutTrees

/-!
# Reassembling the remaining summands at their reduced cost
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Trimming

open Ball SumBall Screen Three Extremal Redraw
open Raw (Expr Trace Marks)
open Assembly Jones.Arborescent.Tree

open Stability (strip)

def removed (d : Presentation) := d.score.level - (strip d).score.level

theorem removed_sum (s t : Presentation) : removed (.sum s t) = removed s + removed t := by
  simp only [removed,strip,Presentation.score,Score.add]
  omega

variable {K L M : Set RoundThree} {s t d : Presentation}

def OpenResult (K : Set RoundThree) (d : Presentation) :=
  ∃ (A : Set Ball) (n : ℤ), Collared A ∧ Draws A n ∧
    Trim K (closeCap A) (removed d) ∧ n ≤ (strip d).score.cost

theorem OpenResult.joined (a : OpenResult L s) (b : OpenResult M t) (h : Cut K L M) :
    OpenResult K (.sum s t) := by
  obtain ⟨A,i,c,p,x,e⟩ := a
  obtain ⟨B,j,f,q,y,g⟩ := b
  refine ⟨join A B,i+j,c.sum f,p.sum q,?_,add_le_add e g⟩
  rw [removed_sum]
  exact .pair h ⟨A,B,i,j,c,f,p,q,ambient_refl _,rfl,rfl⟩ x y

theorem Capped.keep (h : Capped K d) (r : strip d = d) : OpenResult K d := by
  obtain ⟨ρ,p,x,A,t,a,e⟩ := h
  obtain ⟨i,w,u⟩ := (p.draw ⟨0,0⟩ ⟨0,0⟩).2
  obtain ⟨B,c,l,m⟩ := reopen a t w
  rw [OpenResult,removed,r,sub_self]
  exact ⟨B,i,c,l,.keep (e.trans m),u⟩

theorem pin {v : Vertex} (p : Picture (.single v)) (r : v.l = 1 ∧ v.k = 48) :
    Connector.sharp (.single v) := by
  obtain ⟨f,u,a,b⟩ := (p.draw ⟨0,0⟩ ⟨0,0⟩).1
  exact ⟨Connector.pin f.valid u a b r.1,r.2⟩

theorem OpenResult.discard {v : Vertex} (q : v.l = 1 ∧ v.k = 48) (k : Factor K) :
    OpenResult K (.single v) := by
  refine ⟨flat,0,collared_flat,zero,?_,?_⟩
  · rw [removed,strip,ite_eq_left q]
    change Trim _ _ (v.l - 0)
    rw [q.1,sub_zero]
    exact .discard k empty
  · rw [strip,ite_eq_left q]; exact le_rfl

theorem Capped.trim (h : Capped K d) : OpenResult K d := by
  induction d generalizing K with
  | empty | split => exact h.keep rfl
  | single v =>
    by_cases q : v.l = 1 ∧ v.k = 48
    · obtain ⟨ρ,p,x,A,t,a,e⟩ := h
      have k := ((sharp_trace t a infinity (pin p q)).pre e).index.2.2 q.1
      exact OpenResult.discard q k
    · exact h.keep (by rw [strip,ite_eq_right q])
  | sum s t ih jh =>
    obtain ⟨ρ,p,x,A,t,a,e⟩ := h
    obtain ⟨L,M,v,l,r⟩ := first_cut t a infinity e rfl
    exact (ih l).joined (jh r) v

def Result (K : Set RoundThree) (d : Presentation) :=
  ∃ (J : Set RoundThree) (Q : Diagram.Presentation J), Trim K J (removed d) ∧
    (Q.left.count:ℤ)+Q.right.count ≤ (strip d).score.cost

theorem OpenResult.close (h : OpenResult K d) : Result K d := by
  obtain ⟨A,i,_,p,u,v⟩ := h
  obtain ⟨Q,e⟩ := (capped p).presentation (ambient_refl _)
  exact ⟨_,Q,u,e.le.trans v⟩

variable {ρ : Marks} {p : Picture d} {x y : Expr} {A B : Set Ball}

theorem unchanged (h : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (e : Ambient K (Three.round '' numerator A B)) (z : removed d = 0) : Result K d := by
  obtain ⟨w,n,r⟩ := (p.draw ⟨0,0⟩ ⟨0,0⟩).2
  obtain ⟨Q,f⟩ := (Insertion.single_diagram h n a b).presentation e
  have t := Stability.remainder d (p.draw ⟨0,0⟩ ⟨0,0⟩).1
  unfold removed at z
  simp only [Stability.Remainder] at t
  exact ⟨K,Q,by rw [show removed d = 0 from z];exact .keep (ambient_refl _),by omega⟩

theorem trim (h : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (e : Ambient K (Three.round '' numerator A B)) : Result K d := by
  cases d with
  | empty | split => exact unchanged h a b e (sub_self _)
  | single v =>
    by_cases q : v.l = 1 ∧ v.k = 48
    · have k := ((sharp_trace h a b (pin p q)).pre e).index.2.2 q.1
      apply OpenResult.close
      exact OpenResult.discard q k
    · exact unchanged h a b e (by rw [removed,strip,ite_eq_right q,sub_self])
  | sum s t =>
    obtain ⟨L,M,v,l,r⟩ := first_cut h a b e rfl
    exact (l.trim.joined r.trim v).close

end Jones.Arborescent.Pillow.Geometry.Trimming
