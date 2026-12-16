import ArborescentTopology.Threading

/-!
# Moving all attachments off an integral or vertical leaf before reduction
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Raw (Expr Root)
open Three Redraw

variable {T A B C D : Set Ball} {n m k : ℤ} {q r s : ℕ} {x y z u v : Expr}

theorem peel (a : Weighted T x A n q) (b : Weighted T y B m r)
    (h : Load T D C k s) :
    ∃ E F i j l p, Weighted T x E i l ∧ Weighted T y F j p ∧
      Ambient (numerator (join A B) C) (numerator (join E F) D) ∧
      i+j = n+m+k ∧ l+p = q+r+s := by
  induction h generalizing A B n m q r with
  | start _ => exact ⟨_,_,_,_,_,_,a,b,ambient_refl _,by omega,by omega⟩
  | move _ _ e ih =>
    obtain ⟨_,_,_,_,_,_,t,w,g,l,k⟩ := ih a b
    exact ⟨_,_,_,_,_,_,t,w,(numerator_relative (.refl _) e).trans g,l,k⟩
  | @tie C J n' m' q' r' _ j w i ih =>
    cases i
    · obtain ⟨Y,y',f⟩ := thread b j w true
      obtain ⟨_,_,_,_,_,_,d,u,g,l,t⟩ := ih a y'
      have e := (associate (join A B) J C).symm.trans
        (numerator_relative ((join_associate A B J).trans (join_relative (.refl A) f)) (.refl C))
      exact ⟨_,_,_,_,_,_,d,u,e.trans g,by omega,by omega⟩
    obtain ⟨X,x',f⟩ := thread a j w false
    obtain ⟨_,_,_,_,_,_,d,u,g,l,t⟩ := ih x' b
    have e := (four_balls J A B C).symm.trans ((associate (join J A) B C).symm.trans
      (numerator_relative (join_relative f (.refl B)) (.refl C)))
    exact ⟨_,_,_,_,_,_,d,u,e.trans g,by omega,by omega⟩

theorem expose (a : Weighted T (.sum x y) A n q) (b : Weighted T z B m r) :
    ∃ D E F i j l p, Weighted T x D i l ∧ Weighted T y E j p ∧ Weighted T z F m r ∧
      Ambient (numerator A B) (numerator (join D E) F) ∧ n = i+j ∧ q = l+p := by
  obtain ⟨k,D,E,i,j,l,p,d,e,rfl,rfl,rfl⟩ := a
  let g := opposite ⟨M.one,k⟩
  have t := b.shift g.offset
  have h : g.linearPart = M.one := (opposite_part _).trans rfl
  rw [← h] at t
  exact ⟨D,E,_,_,_,_,_,d,e,t,transfer _ _ ⟨M.one,k⟩ rfl,rfl,rfl⟩

theorem root (h : Root x y u v) (a : Weighted T x A n q) (b : Weighted T y B m r) :
    ∃ D E i j l p, Weighted T u D i l ∧ Weighted T v E j p ∧
      Ambient (numerator A B) (numerator D E) ∧ i+j = n+m ∧ l+p = q+r := by
  induction h generalizing A B n m q r with
  | same => exact ⟨_,_,_,_,_,_,a,b,ambient_refl _,rfl,rfl⟩
  | swap => exact ⟨_,_,_,_,_,_,b,a,numerator_swap ..,add_comm ..,add_comm ..⟩
  | cycle =>
    obtain ⟨D,E,F,_,_,_,_,d,e,f,h,rfl,rfl⟩ := expose a b
    exact ⟨_,_,_,_,_,_,e.sum f,d,h.trans (SumBall.cycle ..),by omega,by omega⟩
  | turn =>
    obtain ⟨k,D,d,rfl⟩ := a
    let g := opposite ⟨M.turn,k⟩
    have l : g.linearPart = M.turn := (opposite_part _).trans rfl
    refine ⟨D,applyMap (onSphere g) B,_,m,_,r,d,⟨g.offset,B,b,?_⟩,
      transfer _ _ ⟨M.turn,k⟩ rfl,rfl,rfl⟩
    rw [action, ← l]
  | down =>
    obtain ⟨k,D,d,rfl⟩ := a
    let g := opposite ⟨M.twist 1,k⟩
    have l : g.linearPart = M.twist 1 := (opposite_part _).trans rfl
    refine ⟨D,applyMap (onSphere g) B,_,m,_,r,d,⟨g.offset,B,b,?_⟩,
      transfer _ _ ⟨M.twist 1,k⟩ rfl,rfl,rfl⟩
    rw [action, ← l]
  | back =>
    obtain ⟨k,D,d,rfl⟩ := a
    let g := opposite ⟨M.twist (-1),k⟩
    have l : g.linearPart = M.twist (-1) := (opposite_part _).trans rfl
    refine ⟨D,applyMap (onSphere g) B,_,m,_,r,d,⟨g.offset,B,b,?_⟩,
      transfer _ _ ⟨M.twist (-1),k⟩ rfl,rfl,rfl⟩
    rw [action, ← l]
  | thenDo _ _ ih jh =>
    obtain ⟨D,E,_,_,_,_,d,e,f,h,l⟩ := ih a b
    obtain ⟨_,_,_,_,_,_,u,v,t,w,z⟩ := jh d e
    exact ⟨_,_,_,_,_,_,u,v,f.trans t,w.trans h,z.trans l⟩

end Jones.Arborescent.Pillow.Geometry.Insertion
