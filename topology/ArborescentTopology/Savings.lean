import ArborescentTopology.TightTrace

/-!
# Removing spherical components while retaining an explicit budget for the remaining drawing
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

def Saved (K : Set RoundThree) (i k : ℤ) :=
  ∃ (A : Set Ball) (n : ℤ), Collared A ∧ Draws A n ∧ Trim K (closeCap A) i ∧ n + 10*i ≤ k

theorem Saved.enlarge (h : Saved K i k) (p : k ≤ l) : Saved K i l := by
  obtain ⟨A,n,c,a,t,u⟩ := h
  exact ⟨A,n,c,a,t,u.trans p⟩

theorem Saved.combine (h : Cut K L M) (a : Saved L i k) (b : Saved M j l) :
    Saved K (i+j) (k+l) := by
  obtain ⟨A,n,c,f,t,u⟩ := a
  obtain ⟨B,m,d,g,v,w⟩ := b
  exact ⟨_,_,c.sum d,f.sum g,
    .pair h ⟨A,B,n,m,c,d,f,g,Screen.ambient_refl _,rfl,rfl⟩ t v,by omega⟩

def Savings (x y : Expr) (s : Forest) :=
  ∀ {A B : Set Ball} {K : Set RoundThree}, Placed join x A → Placed join y B →
    Ambient K (Three.round '' numerator A B) →
    ∀ i : ℤ, 0 < i → i ≤ sphericalCount s → Saved K i ((x.cost:ℤ)+y.cost)

theorem Savings.root (r : Root x y a b) (h : Savings a b s) : Savings x y s := by
  intro A B K u v m i k l
  obtain ⟨D,E,p,q,e⟩ := root_motion r u v
  exact (h p q (m.trans (e.transport Three.round)) i k l).enlarge (by have := root_cost r;omega)

theorem Savings.wind {d : Expr} (a : z.box) (q : z.vec.q.natAbs = 1)
    (w : Wind (z.vec.p*z.vec.q) x d) (c : d.cost ≤ x.cost + z.cost) (h : Savings d y s) :
    Savings (.sum x y) z s := by
  intro A B K u v m i k l
  obtain ⟨D,E,F,f,g,r,t⟩ := expose_sum u v
  obtain ⟨G,p,b⟩ := wind_motion f g r a q w
  exact (h p g (m.trans ((t.trans b).transport Three.round)) i k l).enlarge
    (by rw [Expr.cost];omega)

theorem Savings.cap (h : Savings x infBox s) (a : Placed join x A)
    (u : 0 ≤ i) (v : i ≤ sphericalCount s) : Saved (closeCap A) i x.cost := by
  rcases u.eq_or_lt with rfl|e
  · exact ⟨A,_,placed_collared a,⟨_,_,a,.refl _,rfl⟩,.keep (Screen.ambient_refl _),by omega⟩
  have t := h a infinity (Screen.ambient_refl _) i e v
  exact t.enlarge (by simp [infBox,Expr.cost])

theorem Savings.split (a : z.box) (q : z.vec.q = 0)
    (f : Savings x infBox s) (g : Savings y infBox t) : Savings (.sum x y) z (.sum s t) := by
  intro A B K u v m i k l
  obtain ⟨D,E,F,p,r,b,w⟩ := expose_sum u v
  rw [vertical_leaf b a q] at w
  have H := m.trans (w.transport Three.round)
  have c : Cut K (closeCap D) (closeCap E) :=
    ⟨D,E,_,_,placed_collared p,placed_collared r,⟨_,D,p,.refl _,rfl⟩,⟨_,E,r,.refl _,rfl⟩,H,rfl,rfl⟩
  rw [spherical_sum] at l
  let j := min i (sphericalCount s:ℤ)
  have h := f.cap (i := j) p (le_min k.le (Int.natCast_nonneg _)) (min_le_right _ _)
  have t' := g.cap (i := i-j) r (sub_nonneg.mpr (min_le_left _ _)) (by unfold j;omega)
  have e := h.combine c t'
  rw [show j+(i-j) = i by omega] at e
  exact e.enlarge (by rw [Expr.cost];omega)

end Budget

end Jones.Arborescent.Pillow.Geometry.Direct
