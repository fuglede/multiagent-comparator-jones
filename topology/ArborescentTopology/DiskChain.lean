import ArborescentTopology.DiskLabels

/-!
# Reduced sequences of exchanges and separation of the ball images
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Set Ball Comparison Direct

variable {α : Type} {j : α → Plane → Boundary} {K : Bool → Set RoundThree}
    {r : Ball → RoundThree} {D : Transitions j K} {l : Bool → Ball → SphereMap}
    {x y : Ball} {b c e : Bool} {f g : SphereMap}

/-- Read an exchange from right to left. An incoming ball is either the
initial one or lies in a different region from the next exchange. -/
inductive Chain (D : Transitions j K) : Bool → Bool → SphereMap → Prop
  | stay (b : Bool) : Chain D b b 1
  | cross {b c : Bool} (i : α) {f : SphereMap} (t : Chain D (!b) c f)
      (a : (f = 1 ∧ (!b) = c) ∨ ∃ k, i ≠ k ∧ MapsTo f body (D.region k)) :
      Chain D b c (D.step b i * f)

theorem one_step (D : Transitions j K) (b : Bool) (i : α) : Chain D b (!b) (D.step b i) := by
  simpa only [mul_one] using Chain.cross (D := D) (b := b) i (.stay _) (.inl ⟨rfl,rfl⟩)

theorem first_region (D : Transitions j K) (b : Bool) (i : α)
    (a : f = 1 ∨ ∃ k, i ≠ k ∧ MapsTo f body (D.region k)) :
    MapsTo (D.step b i * f) body (D.region i) := by
  rcases a with rfl|⟨k,v,m⟩
  · rw [mul_one];exact D.lands _ _
  exact fun _ h => (D.deeper b i k v (m h)).1

theorem Chain.prepend (t : Chain D (!b) c f) (i : α) :
    Chain D b c (D.step b i * f) := by
  generalize q : (!b) = z at t
  cases t with
  | stay => rw [← q,mul_one];exact one_step _ _ _
  | @cross z c k h p a =>
    subst z
    rw [Bool.not_not] at p
    by_cases m : i = k
    · subst k
      rw [← D.undo b i,show (D.step b i).symm = (D.step b i)⁻¹ from rfl,mul_inv_cancel_left]
      exact p
    exact .cross i (.cross k (by rwa [Bool.not_not]) a)
      (.inr ⟨k,m,first_region D _ k (a.imp_left And.left)⟩)

theorem Chain.comp (s : Chain D b c f) (t : Chain D c e g) : Chain D b e (f * g) := by
  induction s with
  | stay => rwa [one_mul]
  | cross i _ _ ih => rw [mul_assoc];exact (ih t).prepend i

theorem Chain.reverse (t : Chain D b c f) : Chain D c b f⁻¹ := by
  induction t with
  | stay => rw [inv_one];exact .stay _
  | @cross b c i f t a ih =>
    rw [mul_inv_rev,show (D.step b i)⁻¹ = D.step (!b) i from D.undo b i]
    exact ih.comp (by simpa only [Bool.not_not] using one_step D (!b) i)

theorem Chain.meet (t : Chain D b c f) {z : RoundThree} (h : z ∈ body) (v : f z ∈ body) :
    f z = z ∧ (b = c ∨ z ∈ range rim) := by
  cases t with
  | stay => exact ⟨rfl,.inl rfl⟩
  | @cross b c i f t a =>
    rcases a with ⟨rfl,_⟩|⟨k,n,m⟩
    · exact (D.touch b i z h v).imp_right Or.inr
    exact ((D.deeper b i k n (m h)).2 v).elim

theorem Chain.marks (t : Chain D b c f) :
    (∀ z ∈ body, f z ∈ K b ↔ z ∈ K c) ∨ (∀ z ∈ body, f z ∉ K b) := by
  induction t with
  | stay => exact .inl (fun _ _ => Iff.rfl)
  | @cross b c i f t a ih =>
    rcases D.marked b i with m|m
    · exact ih.imp
        (fun p z v => (m _).trans (p z v))
        (fun p z v => mt (m _).mp (p z v))
    exact .inr (fun _ v => disjoint_left.mp m (first_region D b i (a.imp_left And.left) v))

theorem Labels.near (t : Labels r D l) (v : Continuous r) (x : Ball) :
    ∀ᶠ y in 𝓝 x, ∀ b, y ∈ sideOf r b → x ∈ sideOf r b ∧ l b y = l b x := by
  apply eventually_all.mpr
  intro b
  by_cases a : x ∈ sideOf r b
  · exact (t.local_label b x a).mono (fun _ q u => ⟨a,q u⟩)
  filter_upwards [(side_closed_of v b).isOpen_compl.mem_nhds a] with y m
  exact fun g => (m g).elim

theorem Labels.cross (t : Labels r D l) (a : x ∈ sideOf r b) (d : x ∈ sideOf r c) :
    Chain D b c ((l b x)⁻¹ * l c x) := by
  have g (a : x ∈ sideOf r false) (d : x ∈ sideOf r true) :
      Chain D false true ((l false x)⁻¹ * l true x) := by
    obtain ⟨i,_,_,_,q⟩ := t.along x ⟨a,d⟩
    rw [q,inv_mul_cancel_left]
    exact one_step _ _ _
  by_cases u : b = c
  · subst c;rw [inv_mul_cancel];exact .stay _
  cases b <;> cases c
  · contradiction
  · exact g a d
  · simpa only [mul_inv_rev,inv_inv] using (g d a).reverse
  contradiction

theorem Labels.relative (t : Labels r D l) (v : Continuous r)
    (a : x ∈ sideOf r b) (d : y ∈ sideOf r c) :
    Chain D b c ((l b x)⁻¹ * l c y) := by
  let R (x y) := ∀ b c, x ∈ sideOf r b → y ∈ sideOf r c →
    Chain D b c ((l b x)⁻¹ * l c y)
  have := Branched.ball_connected
  suffices R x y from this b c a d
  apply isPreconnected_univ.induction₂ R _ _ _ (mem_univ x) (mem_univ y)
  · intro x _
    rw [nhdsWithin_univ]
    filter_upwards [t.near v x] with y h
    intro b c s m
    rw [(h c m).2]
    exact t.cross s (h c m).1
  · intro x y z _ _ _ p q a b h k
    obtain ⟨i,u⟩ := on_side r y
    simpa only [mul_assoc,mul_inv_cancel_left] using (p a i h u).comp (q i b u k)
  intro x y _ _ p a b h k
  simpa only [mul_inv_rev,inv_inv] using (p b a k h).reverse

end Jones.Arborescent.Pillow.Geometry.Brown
