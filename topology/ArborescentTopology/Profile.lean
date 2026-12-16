import ArborescentTopology.Primitive

/-!
# The restriction of each additive cocycle to the peripheral torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Patch

variable {X G : Type} [TopologicalSpace X] [AddCommGroup G]
variable {i : Torus → X} {x : V} {c d : Cochain X G} {a b : G}

/-- A cocycle's boundary periods are the alternating pairing with x,
multiplied by a single group element. -/
def Traces (i : Torus → X) (x : V) (c : Cochain X G) (a : G) :=
  Row (pull c i) (-(x.p • a)) (x.q • a)

structure Profile (i : Torus → X) (x : V) : Prop where
  primitive : Primitive x
  restrict : ∀ {G : Type} [AddCommGroup G] {c : Cochain X G}, Closed c →
    ∃ a : G, Traces i x c a ∧ (a = 0 → Exact c)
  extend : ∀ {G : Type} [AddCommGroup G] (a : G),
    ∃ c : Cochain X G, Closed c ∧ Traces i x c a

namespace Traces

omit [TopologicalSpace X] in
theorem unique (p : Traces i x c a) (q : Traces i x c b) (h : Primitive x) : a = b := by
  obtain ⟨l,r⟩ := Row.unique p q
  exact h.inject r (neg_injective l)

omit [TopologicalSpace X] in
theorem sub (p : Traces i x c a) (q : Traces i x d b) : Traces i x (c-d) (a-b) := by
  have t := Row.sub p q
  change Row (pull c i - pull d i) _ _
  rw [zsmul_sub,zsmul_sub,neg_sub,← neg_sub_neg (x.p • a)]
  exact t

theorem congr (p : Traces i x c a) (k : Continuous i) (e : Exact (d-c)) : Traces i x d a :=
  Row.congr p (e.pullback k)

omit [TopologicalSpace X] in
theorem mark (p : Traces i x c a) (g : M.Marking) :
    Traces (i ∘ lift (undoMark g)) (g.linearPart.act x) c a := by
  have e := Row.chart p (undoMark g)
  change Row (pull (pull c i) (lift (undoMark g))) _ _
  simp only [undoMark,M.inv,M.act,add_zsmul,neg_smul,smul_neg,← mul_zsmul,neg_neg] at e ⊢
  rw [add_comm ((g.linearPart.c*x.q) • a),neg_add,add_comm ((g.linearPart.a*x.q) • a)]
  exact e

end Traces

theorem Profile.exact_iff (P : Profile i x) (hi : Continuous i)
    (h : Closed c) (k : Closed d) (p : Traces i x c a) (q : Traces i x d b) :
    Exact (c-d) ↔ a = b := by
  constructor
  · intro e
    exact p.unique (q.congr hi e) P.primitive
  rintro rfl
  obtain ⟨g,u,v⟩ := P.restrict (h.sub k)
  exact v ((u.unique (p.sub q) P.primitive).trans (sub_self _))

theorem Profile.mark (P : Profile i x) (g : M.Marking) (h : g.linearPart.det = 1) :
    Profile (i ∘ lift (undoMark g)) (g.linearPart.act x) where
  primitive := by
    have e : g.linearPart.inv.act (g.linearPart.act x) = x := by
      unfold M.det at h
      apply V.eq <;> simp only [M.inv,M.act] <;> grind
    exact Primitive.of_mark (m := g.linearPart.inv) (by rw [e];exact P.primitive)
  restrict t := by
    obtain ⟨a,p,q⟩ := P.restrict t
    exact ⟨a,p.mark _,q⟩
  extend a := by
    obtain ⟨c,p,q⟩ := P.extend a
    exact ⟨c,p,q.mark _⟩

theorem standard_profile : Profile standard.port ⟨1,0⟩ where
  primitive := ⟨1,0,rfl⟩
  restrict h := by
    obtain ⟨a,p⟩ := h.solid
    refine ⟨a,?_,fun e => Circ.zero (e ▸ p)⟩
    simpa [Traces,standard] using p.wall_row
  extend a := by
    obtain ⟨c,h,p⟩ := Circ.realize (X := Diamond) a
    exact ⟨c,h,by simpa [Traces,standard] using p.wall_row⟩

end Jones.Arborescent.Pillow.Geometry.Periods
