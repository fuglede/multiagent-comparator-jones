import ArborescentTopology.SeamLoop

/-!
# Composition of smoothings with the number of internal components
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Resolution

open Topology unitInterval Ball SumBall

attribute [local irreducible] Ball.pt slice embed

def direction (i : Bool) : V := if i then ⟨0, 1⟩ else ⟨1, 0⟩

def basic (i : Bool) := slope (direction i)

inductive Smooth : Set Ball → Bool → ℕ → Prop
  | start (i : Bool) : Smooth (basic i) i 0
  | move {A B i n} : Smooth A i n → Relative A B → Smooth B i n
  | extra {A C i n} : Smooth A i n → Piece C → Disjoint A C → Inside C → Smooth (A ∪ C) i (n+1)

variable {A B C : Set Ball} {i j : Bool} {n m : ℕ}

theorem mirror_basic (i) : mirror '' basic i = basic i := by
  rw [basic, reflected_slope]
  apply slope_sign
  cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem neutral_left (i) : Relative (basic i) (join flat (basic i)) := by
  have c : Collared (basic i) := by
    cases i
    · exact collared_flat
    · exact placed_collared ((Three.vertical_placed _).mpr rfl)
  have h := (neutral c).coneMap_image reflect
  change Relative (mirror '' basic i) (mirror '' join (basic i) (basic false)) at h
  rw [mirror_join, mirror_basic, mirror_basic] at h
  exact h

def loop (i j : Bool) : ℕ := if i && j then 1 else 0

theorem basic_join (i j) : Smooth (join (basic i) (basic j)) (i || j) (loop i j) := by
  cases i
  · exact (Smooth.start j).move (neutral_left j)
  cases j
  · exact (Smooth.start true).move
      (neutral (placed_collared ((Three.vertical_placed _).mpr rfl)))
  · change Smooth (join (slope ⟨0, 1⟩) (slope ⟨0, 1⟩)) true 1
    rw [vertical_loop]
    exact ((Smooth.start true).move outer_relative).extra inner_piece outer_disjoint inner_interior

theorem Smooth.left_extra (a : Smooth (join A B) i n) (p : Piece C) (d : Disjoint A C)
    (k : Inside C) : Smooth (join (A ∪ C) B) i (n+1) := by
  have e : join (A ∪ C) B = join A B ∪ embed false '' C := by
    simp only [join, Set.image_union]
    ac_rfl
  rw [e]
  apply a.extra (p.image (embed_embedding false).continuous) _ (k.embed_image false)
  apply Set.disjoint_union_left.mpr
  refine ⟨mapped_disjoint (embed_embedding false).injective d, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, _, rfl⟩ ⟨x, b, h⟩
  obtain ⟨u, rfl, _⟩ := (embed_meet x y).mp h
  exact k _ b

theorem Smooth.right_extra (a : Smooth (join A B) i n) (p : Piece C) (d : Disjoint B C)
    (k : Inside C) : Smooth (join A (B ∪ C)) i (n+1) := by
  rw [join, Set.image_union, ← Set.union_assoc]
  apply a.extra (p.image (embed_embedding true).continuous) _ (k.embed_image true)
  apply Set.disjoint_union_left.mpr
  refine ⟨?_, mapped_disjoint (embed_embedding true).injective d⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, _, rfl⟩ ⟨y, b, h⟩
  obtain ⟨u, _, rfl⟩ := (embed_meet x y).mp h.symm
  exact k _ b

theorem Smooth.sum (a : Smooth A i n) (b : Smooth B j m) :
    Smooth (join A B) (i || j) (n+m+loop i j) := by
  induction a with
  | start i =>
    induction b with
    | start j => simpa only [Nat.zero_add] using basic_join i j
    | move _ h ih => exact ih.move (join_relative (.refl _) h)
    | @extra _ _ j m _ h d k ih =>
      rw [show 0 + (m+1) + loop i j = (0 + m + loop i j) + 1 by omega]
      exact ih.right_extra h d k
  | move _ h ih => exact ih.move (join_relative h (.refl _))
  | @extra _ _ i n _ h d k ih =>
    rw [show (n+1) + m + loop i j = (n + m + loop i j) + 1 by omega]
    exact ih.left_extra h d k

theorem Smooth.mark (a : Smooth A i n) (g : M) (k : V) (t : Bool → Bool)
    (r : g.det = 1) (v : ∀ b, V.Projective (g.act (direction b)) (direction (t b))) :
    Smooth (action g k A) (t i) n := by
  induction a with
  | start i =>
    rw [basic, action_slope _ _ _ r, slope_sign (v i)]
    exact .start _
  | move _ h ih => exact ih.move (action_relative h g k r)
  | extra _ p d h ih =>
    obtain ⟨H, _, e⟩ := marking_path ⟨g, k⟩ r
    have q : ⇑(H.atTime 1) = onSphere ⟨g, k⟩ := funext e
    rw [action, ← q, applyMap_homeo, Set.image_union]
    rw [action, ← q, applyMap_homeo] at ih
    let f := coneMap (H.atTime 1)
    exact ih.extra (p.image f.continuous) (mapped_disjoint f.injective d) (h.cone_image _)

theorem Smooth.flip (a : Smooth A i n) (k) : Smooth (action M.one k A) i n := by
  apply a.mark M.one k id (by decide)
  rintro (_ | _) <;> exact Or.inl rfl

theorem Smooth.turn (a : Smooth A i n) (k) : Smooth (action M.turn k A) (!i) n := by
  apply a.mark M.turn k Bool.not (by decide)
  rintro (_ | _)
  · exact Or.inr rfl
  · exact Or.inl rfl

end Jones.Arborescent.Pillow.Geometry.Resolution
