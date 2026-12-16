import ArborescentTopology.Sphere

/-!
# Integral directions on the marked sphere

A slope is represented by the union of the projected parallel lines
through the integer lattice. Affine markings with integral offsets
carry the full set of lines to that of the transformed direction.
For the horizontal slope the set consists of two embedded intervals.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology unitInterval

def along (d k : V) (t : ℝ) : Boundary :=
  proj (t * d.q + k.q, t * d.p + k.p)

def lines (d : V) : Set Boundary := {p | ∃ k t, along d k t = p}

theorem lines_sign {d e : V} (h : V.Projective d e) : lines d = lines e := by
  rcases h with rfl | rfl
  · rfl
  ext p
  constructor <;> rintro ⟨k, t, rfl⟩ <;> refine ⟨k, -t, ?_⟩ <;>
    simp [along, V.sign]

theorem affine_line (g : M.Marking) (d k : V) (t : ℝ) :
    onSphere g (along d k t) = along (g.linearPart.act d) (g.move k) t := by
  change proj (affine g (t * d.q + k.q, t * d.p + k.p)) = _
  apply congrArg proj
  simp only [affine, shift, linear, M.Marking.move, M.plus, M.act, Prod.mk.injEq]
  push_cast
  constructor <;> ring

private theorem offset_onto (g : M.Marking) (h : g.linearPart.det = 1) :
    Function.Surjective g.move := by
  intro k
  refine ⟨g.linearPart.inv.act ⟨k.q - g.offset.q, k.p - g.offset.p⟩, ?_⟩
  apply V.eq
  · change g.linearPart.a * _ + g.linearPart.b * _ + _ = _
    simp only [M.act, M.inv]
    unfold M.det at h
    grind
  · simp only [M.Marking.move, M.plus, M.act, M.inv]
    unfold M.det at h
    grind

theorem affine_lines (g : M.Marking) (h : g.linearPart.det = 1) (d : V) :
    onSphere g '' lines d = lines (g.linearPart.act d) := by
  ext p
  constructor
  · rintro ⟨_, ⟨k, t, rfl⟩, rfl⟩
    exact ⟨g.move k, t, (affine_line g d k t).symm⟩
  · rintro ⟨k, t, rfl⟩
    obtain ⟨v, rfl⟩ := offset_onto g h k
    exact ⟨_, ⟨v, t, rfl⟩, affine_line g d v t⟩

def horizontal (b : Bool) (t : I) := face (false, t, bit b)

theorem horizontal_eq {i j : Bool} {s t : I} :
    horizontal i s = horizontal j t ↔ s = t ∧ i = j := by
  rw [horizontal, horizontal, face_eq]
  have e : bit i = bit j ↔ i = j := by cases i <;> cases j <;> simp [bit]
  simp [e]

theorem horizontal_embedding (b : Bool) : IsEmbedding (horizontal b) := by
  have c : Continuous (horizontal b) :=
    face_continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  exact (c.isClosedEmbedding (fun _ _ h => (horizontal_eq.mp h).1)).isEmbedding

theorem bit_mod (i : ℤ) :
    ∃ b : Bool, (i : ℝ) = (bit b : ℝ) + 2 * ((i / 2 : ℤ) : ℝ) := by
  rcases (show i = 0 + 2 * (i / 2) ∨ i = 1 + 2 * (i / 2) by omega) with h | h
  · refine ⟨false, ?_⟩
    change (i : ℝ) = 0 + 2 * _
    exact_mod_cast h
  · refine ⟨true, ?_⟩
    change (i : ℝ) = 1 + 2 * _
    exact_mod_cast h

theorem horizontal_lines :
    lines ⟨1, 0⟩ = {p | ∃ b t, horizontal b t = p} := by
  ext p
  constructor
  · rintro ⟨v, t, rfl⟩
    simp only [along, Int.cast_one, Int.cast_zero, mul_one, mul_zero, zero_add]
    obtain ⟨⟨u, w⟩, a, h⟩ := Strip.cover periods (t + v.q, (v.p : ℝ))
    have z : ∃ i : ℤ, w = i := by
      rcases h with ⟨k, e | e⟩
      · refine ⟨v.p + 2 * k.p, ?_⟩
        push_cast
        exact congrArg Prod.snd e
      · refine ⟨-v.p + 2 * k.p, ?_⟩
        push_cast
        exact congrArg Prod.snd e
    obtain ⟨i, rfl⟩ := z
    obtain ⟨b, hb⟩ := bit_mod i
    refine ⟨b, ⟨u, a⟩, Eq.trans ?_ (proj_eq.mpr h)⟩
    symm
    exact proj_eq.mpr ⟨⟨0, i/2⟩, Or.inl (Prod.ext (by simp [period]) hb)⟩
  · rintro ⟨b, t, rfl⟩
    refine ⟨⟨0, M.bit b⟩, t, ?_⟩
    cases b <;> simp [along, M.bit, horizontal, bit, face, front]

theorem corners_lines : lines ⟨0, 0⟩ = {p | Path.Corner p} := by
  ext p
  change p ∈ lines ⟨0, 0⟩ ↔ Path.Corner p
  rw [marked_iff]
  constructor
  · rintro ⟨v, t, rfl⟩
    obtain ⟨i, a⟩ := bit_mod v.q
    obtain ⟨j, b⟩ := bit_mod v.p
    refine ⟨(i, j), ?_⟩
    simp only [along, Int.cast_zero, mul_zero, zero_add]
    exact (proj_eq.mpr ⟨⟨v.q/2, v.p/2⟩, Or.inl (Prod.ext a b)⟩).symm
  · rintro ⟨⟨i, j⟩, rfl⟩
    refine ⟨⟨M.bit i, M.bit j⟩, 0, ?_⟩
    cases i <;> cases j <;> simp [along, M.bit, mark, bit, face, front]

theorem affine_corners (g : M.Marking) (h : g.linearPart.det = 1) :
    onSphere g '' {p : Boundary | Path.Corner p} = {p | Path.Corner p} := by
  rw [← corners_lines, affine_lines g h]
  simp [M.act]

end Jones.Arborescent.Pillow.Geometry
