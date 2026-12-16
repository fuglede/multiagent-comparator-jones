import ArborescentTopology.Halves

/-!
# Counting transverse double points of the projected subset
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

/-- Distinct spatial points lying above the same location in the picture. -/
def doubles {X Y : Type} (π : X → Y) (A : Set X) : Set Y :=
  {p | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ π x = p ∧ π y = p}

def Binary {X Y : Type} (π : X → Y) (A : Set X) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, π x = π y → π x = π z → x = y ∨ x = z ∨ y = z

def diagonal (b : Bool) (t : I) : Plane :=
  (2*(t:ℝ)-1, Disk.side b (2*(t:ℝ)-1))

theorem diagonal_center (b : Bool) : diagonal b Patch.half = (0,0) := by
  cases b <;> norm_num [diagonal, Disk.side, Patch.half]

/-- Both branches pass through the point as opposite diagonals in one
plane chart. The two central lifts must be distinct. -/
def Transverse {X : Type} [TopologicalSpace X] (π : X → Plane) (A : Set X) (p : Plane) :=
  ∃ (H : Plane ≃ₜ Plane) (f : Bool → I → X), H (0,0) = p ∧
    f false Patch.half ≠ f true Patch.half ∧ (∀ b, Continuous (f b)) ∧
    ∀ b t, f b t ∈ A ∧ π (f b t) = H (diagonal b t)

theorem Transverse.double {X : Type} [TopologicalSpace X] {π : X → Plane} {A : Set X}
    {p : Plane} (h : Transverse π A p) : p ∈ doubles π A := by
  obtain ⟨H, f, rfl, d, _, e⟩ := h
  exact ⟨_, (e false Patch.half).1, _, (e true Patch.half).1, d,
    (e ..).2.trans (congrArg H (diagonal_center _)),
    (e ..).2.trans (congrArg H (diagonal_center _))⟩

theorem Transverse.mono {X : Type} [TopologicalSpace X] {π : X → Plane} {A B : Set X}
    {p : Plane} (h : Transverse π A p) (e : A ⊆ B) : Transverse π B p := by
  obtain ⟨H, f, r, d, c, k⟩ := h
  exact ⟨H, f, r, d, c, fun b t => ⟨e (k b t).1, (k b t).2⟩⟩

variable {X Y Z W : Type} {π : X → Y} {A B : Set X}

theorem doubles_image {ρ : Z → W} {f : X → Z} {g : Y → W}
    (a : Function.Injective f) (b : Set.InjOn g (π '' A))
    (e : ∀ x ∈ A, ρ (f x) = g (π x)) :
    doubles ρ (f '' A) = g '' doubles π A := by
  ext p
  constructor
  · rintro ⟨_, ⟨x, h, rfl⟩, _, ⟨y, k, rfl⟩, d, rfl, r⟩
    rw [e x h, e y k] at r
    exact ⟨π x, ⟨x, h, y, k, fun t => d (congrArg f t), rfl,
      b ⟨y, k, rfl⟩ ⟨x, h, rfl⟩ r⟩, (e x h).symm⟩
  · rintro ⟨_, ⟨x, h, y, k, d, rfl, t⟩, rfl⟩
    exact ⟨_, ⟨x, h, rfl⟩, _, ⟨y, k, rfl⟩, a.ne d, e x h, by rw [e y k, t]⟩

theorem Binary.image (h : Binary π A) {ρ : Z → W} {f : X → Z} {g : Y → W}
    (b : Set.InjOn g (π '' A)) (e : ∀ x ∈ A, ρ (f x) = g (π x)) :
    Binary ρ (f '' A) := by
  rintro _ ⟨x, i, rfl⟩ _ ⟨y, j, rfl⟩ _ ⟨z, k, rfl⟩ p q
  rw [e x i, e y j] at p
  rw [e x i, e z k] at q
  rcases h x i y j z k (b ⟨x, i, rfl⟩ ⟨y, j, rfl⟩ p)
      (b ⟨x, i, rfl⟩ ⟨z, k, rfl⟩ q) with rfl | rfl | rfl <;> simp

def Clean (π : X → Y) (A B : Set X) :=
  ∀ x ∈ A, ∀ y ∈ B, π x = π y → x = y

theorem Clean.disjoint (h : Clean π A B) : Disjoint (doubles π A) (doubles π B) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨x, a, y, b, d, rfl, e⟩ ⟨z, c, _, _, _, k, _⟩
  exact d ((h x a z c k.symm).trans (h y b z c (e.trans k.symm)).symm)

theorem Clean.doubles_union (h : Clean π A B) : doubles π (A ∪ B) = doubles π A ∪ doubles π B := by
  ext p
  constructor
  · rintro ⟨x, a | a, y, b | b, d, rfl, e⟩
    · exact Or.inl ⟨x, a, y, b, d, rfl, e⟩
    · exact (d (h x a y b e.symm)).elim
    · exact (d (h y b x a e).symm).elim
    · exact Or.inr ⟨x, a, y, b, d, rfl, e⟩
  · rintro (⟨x,a,y,b,d,e,f⟩ | ⟨x,a,y,b,d,e,f⟩)
    · exact ⟨x, Or.inl a, y, Or.inl b, d, e, f⟩
    · exact ⟨x, Or.inr a, y, Or.inr b, d, e, f⟩

theorem Clean.binary (h : Clean π A B) (a : Binary π A) (b : Binary π B) :
    Binary π (A ∪ B) := by
  rintro x (i | i) y (j | j) z (k | k) p q
  · exact a x i y j z k p q
  · exact Or.inr (Or.inl (h x i z k q))
  · exact Or.inl (h x i y j p)
  · exact Or.inl (h x i y j p)
  · exact Or.inl (h y j x i p.symm).symm
  · exact Or.inl (h y j x i p.symm).symm
  · exact Or.inr (Or.inl (h z k x i q.symm).symm)
  · exact b x i y j z k p q

end Jones.Arborescent.Pillow.Geometry.Screen
