import ArborescentTopology.OpenAgain

/-!
# Keeping both forests of capped knots during the removal of isolated triples
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Trimming

open Ball SumBall Screen Three Extremal Redraw
open Raw (Expr Trace Marks)
open Assembly Jones.Arborescent.Tree

variable {K L M J : Set RoundThree} {i j : ℤ}

theorem Cut.pre (h : Cut K L M) (a : Ambient J K) : Cut J L M := by
  obtain ⟨A,B,n,m,c,d,l,r,u,x,y⟩ := h
  exact ⟨A,B,n,m,c,d,l,r,a.trans u,x,y⟩

/-- A signed pretzel occurs among the pieces of some iterated vertical cut. -/
inductive Occurs : Set RoundThree → Prop
  | here {K : Set RoundThree} (a : Factor K) : Occurs K
  | left {K L M : Set RoundThree} (h : Cut K L M) (a : Occurs L) : Occurs K
  | right {K L M : Set RoundThree} (h : Cut K L M) (a : Occurs M) : Occurs K

/-- Matching trees of genuine vertical cuts. At each leaf one keeps the
same ambient knot, or replaces one signed pretzel by an unknot. -/
inductive Trim : Set RoundThree → Set RoundThree → ℤ → Prop
  | keep {K J : Set RoundThree} (a : Ambient K J) : Trim K J 0
  | discard {K J : Set RoundThree} (a : Factor K) (u : Unknotted J) : Trim K J 1
  | pair {K L M J : Set RoundThree} {i j : ℤ} {U V} (h : Cut K L M) (k : Cut J U V)
      (l : Trim L U i) (r : Trim M V j) : Trim K J (i+j)

theorem Trim.pre (h : Trim K L i) (e : Ambient J K) : Trim J L i := by
  cases h with
  | keep a => exact .keep (e.trans a)
  | discard a u => exact .discard (a.pre e) u
  | pair a b l r => exact .pair (a.pre e) b l r

theorem Trim.index (h : Trim K J i) : 0 ≤ i ∧ (0 < i → Occurs K) := by
  induction h with
  | keep => exact ⟨le_rfl,by omega⟩
  | discard a _ => exact ⟨by decide,fun _ => .here a⟩
  | @pair _ _ _ _ i j _ _ a _ _ _ l r =>
    refine ⟨by omega,fun t => ?_⟩
    by_cases v : 0 < i
    · exact .left a (l.2 v)
    exact .right a (r.2 (by omega))

theorem Trim.connected (h : Trim K J i) (c : IsConnected K) : IsConnected J := by
  induction h with
  | keep a => exact (Trimming.connected a).mp c
  | discard _ u =>
    apply (Trimming.connected ((Ambient.trans u (Ambient.symm empty)))).mpr
    change IsConnected (Diagram.horizontal.close .vertical)
    rw [Diagram.connected_iff]
    unfold Diagram.SingleCycle Diagram.Wiring.single
    decide
  | pair a b _ _ l r =>
    obtain ⟨x,y⟩ := a.connected_iff.mp c
    exact b.connected_iff.mpr ⟨l x,r y⟩

/-- Every input at a vertical cut has its own marked trace with a
vertical second tangle. -/
def Capped (K : Set RoundThree) (d : Presentation) :=
  ∃ (ρ : Marks) (p : Picture d) (x : Expr) (A : Set Ball),
    Trace ρ x Raw.infBox p ∧ Placed join x A ∧ Ambient K (closeCap A)

variable {A B : Set Ball} {x y : Expr} {d : Presentation} {p : Picture d}
variable {ρ : Marks} {s t : Presentation}

theorem first_cut (h : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (u : Ambient K (Three.round '' numerator A B)) (z : d = .sum s t) :
    ∃ L M, Cut K L M ∧ Capped L s ∧ Capped M t := by
  induction h generalizing A B with
  | root r _ ih =>
    obtain ⟨D,E,v,w,m⟩ := root_motion r a b
    exact ih v w (u.trans (m.transport Three.round)) z
  | wind l v f _ ih =>
    obtain ⟨D,E,F,x,y,g,k⟩ := expose_sum a b
    obtain ⟨G,q,m⟩ := wind_motion x y g l v f
    exact ih q y (u.trans ((k.trans m).transport Three.round)) z
  | split l v r w _ _ =>
    cases z
    obtain ⟨D,E,F,x,y,g,k⟩ := expose_sum a b
    rw [vertical_leaf g l v] at k
    exact ⟨_,_,⟨D,E,_,_,placed_collared x,placed_collared y,
      ⟨_,D,x,.refl _,rfl⟩,⟨_,E,y,.refl _,rfl⟩,u.trans (k.transport Three.round),rfl,rfl⟩,
      ⟨_,_,_,D,r,x,ambient_refl _⟩,⟨_,_,_,E,w,y,ambient_refl _⟩⟩
  | base | triple | edge => cases z

end Jones.Arborescent.Pillow.Geometry.Trimming
