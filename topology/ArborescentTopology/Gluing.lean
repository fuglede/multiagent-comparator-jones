import ArborescentTopology.Cylinder

/-!
# Changing the attaching map in a collared gluing

Glue a cylinder to two arbitrary spaces via a and b. The boundary
identification f is made at the right end. This is the actual quotient
of a topological sum. We construct a homeomorphism of the two quotients
and compute it on both outer pieces and on every stationary strand.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Gluing

open unitInterval

variable {B L R : Type}

abbrev Parts (B L R : Type) := L ⊕ (I × B) ⊕ R

variable (a : B → L) (b : B → R)

inductive Seam (f : B → B) : Parts B L R → Parts B L R → Prop
  | left (p : B) : Seam f (.inl (a p)) (.inr (.inl (0, p)))
  | right (p : B) : Seam f (.inr (.inl (1, p))) (.inr (.inr (b (f p))))

abbrev Joined (f : B → B) := Quot (Seam a b f)

def left (f : B → B) (x : L) : Joined a b f := Quot.mk _ (.inl x)
def middle (f : B → B) (z : I × B) : Joined a b f := Quot.mk _ (.inr (.inl z))
def right (f : B → B) (y : R) : Joined a b f := Quot.mk _ (.inr (.inr y))

theorem left_end (f : B → B) (p : B) :
    left a b f (a p) = middle a b f (0, p) := Quot.sound (.left p)

theorem right_end (f : B → B) (p : B) :
    middle a b f (1, p) = right a b f (b (f p)) := Quot.sound (.right p)

variable [TopologicalSpace B]
variable {f g : B → B}

def Compatible (f g : B → B) (e : (I × B) ≃ₜ (I × B)) : Prop :=
  (∀ p, e (0, p) = (0, p)) ∧ ∀ p, ∃ q, e (1, p) = (1, q) ∧ g q = f p

private def changeMiddle (e : (I × B) ≃ₜ (I × B)) : Parts B L R → Parts B L R :=
  Sum.map id (Sum.map e id)

variable {e : (I × B) ≃ₜ (I × B)}

private theorem respects (h : Compatible f g e) {x y : Parts B L R}
    (r : Seam a b f x y) : Seam a b g (changeMiddle e x) (changeMiddle e y) := by
  cases r with
  | left p =>
    change Seam a b g (.inl (a p)) (.inr (.inl (e (0, p))))
    rw [h.1 p]
    exact .left p
  | right p =>
    obtain ⟨q, eq, ep⟩ := h.2 p
    change Seam a b g (.inr (.inl (e (1, p)))) (.inr (.inr (b (f p))))
    rw [eq, ← ep]
    exact .right q

private def descend (h : Compatible f g e) : Joined a b f → Joined a b g :=
  Quot.map (changeMiddle e) (fun _ _ => respects a b h)

variable [TopologicalSpace L] [TopologicalSpace R]

private theorem continuous_descend (h : Compatible f g e) :
    Continuous (descend a b h) :=
  continuous_quot_map _ (continuous_id.sumMap (e.continuous.sumMap continuous_id))

omit [TopologicalSpace L] [TopologicalSpace R] in
private theorem undo (h : Compatible f g e) (k : Compatible g f e.symm)
    (x : Joined a b f) : descend a b k (descend a b h x) = x := by
  induction x using Quot.inductionOn with
  | _ y =>
    change Quot.mk _ (changeMiddle e.symm (changeMiddle e y)) = Quot.mk _ y
    rcases y with y | z | w
    · rfl
    · simp [changeMiddle]
    · rfl

def change (h : Compatible f g e) (k : Compatible g f e.symm) :
    Joined a b f ≃ₜ Joined a b g where
  toFun := descend a b h
  invFun := descend a b k
  left_inv := undo a b h k
  right_inv := undo a b k h
  continuous_toFun := continuous_descend a b h
  continuous_invFun := continuous_descend a b k

variable (H : Isotopy B)

def initial : B → B := H.atTime 0
def finalMap : B → B := H.atTime 1

private theorem matching :
    Compatible (initial H) (finalMap H) (H.cylinder.atTime 1) := by
  refine ⟨H.cylinder_free 1, fun p => ⟨_, H.cylinder_end p, ?_⟩⟩
  exact (H.atTime 1).apply_symm_apply _

private theorem reverse_matching :
    Compatible (finalMap H) (initial H) (H.cylinder.atTime 1).symm := by
  constructor
  · intro p
    exact (H.cylinder.atTime 1).symm_apply_eq.mpr (H.cylinder_free 1 p).symm
  intro p
  refine ⟨(H.atTime 0).symm (H.atTime 1 p), ?_, (H.atTime 0).apply_symm_apply _⟩
  apply (H.cylinder.atTime 1).symm_apply_eq.mpr
  rw [H.cylinder_end, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]

def reglue : Joined a b (initial H) ≃ₜ Joined a b (finalMap H) :=
  change a b (matching H) (reverse_matching H)

/-- The homeomorphism fixes both outer pieces pointwise. On the cylinder
it is the endpoint of the explicit ambient isotopy. -/
theorem reglue_on_parts :
    (∀ x, reglue a b H (left a b (initial H) x) = left a b (finalMap H) x) ∧
    (∀ y, reglue a b H (right a b (initial H) y) = right a b (finalMap H) y) ∧
    ∀ z, reglue a b H (middle a b (initial H) z) =
      middle a b (finalMap H) (H.cylinder.atTime 1 z) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem reglue_on_strand {p : B} (h : ∀ s, H.atTime s p = H.atTime 0 p) (t : I) :
    reglue a b H (middle a b (initial H) (t, p)) = middle a b (finalMap H) (t, p) :=
  congrArg (middle a b (finalMap H)) (H.cylinder_fixed h 1 t)

end Jones.Arborescent.Pillow.Geometry.Gluing
