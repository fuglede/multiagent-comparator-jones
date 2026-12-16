import ArborescentTopology.DiagramProfile

/-!
# The pairing of two primitive columns is the relation after gluing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

attribute [local instance] Branched.two_pos

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B} {x y : V}

theorem matching_iff (p : Primitive y) (a : G) : x.pair y • a = 0 ↔
    ∃ b : G, -(x.p • a) = y.p • b ∧ x.q • a = y.q • b := by
  rw [V.pair,add_zsmul,mul_comm x.q,mul_comm x.p,mul_zsmul,mul_zsmul,add_comm]
  constructor
  · intro e
    obtain ⟨b,t,s⟩ := p.solve e
    exact ⟨b,by rw [t,neg_neg],s⟩
  rintro ⟨b,t,s⟩
  rw [s,smul_comm y.p y.q,← t,smul_neg,add_neg_cancel]

theorem matching {c : Cochain (filling C D).Space G} {a b : G}
    (l : Traces C.port x (pull c (filling C D).left) a)
    (r : Traces D.port y (pull c (filling C D).right) b) :
    -(x.p • a) = y.p • b ∧ x.q • a = y.q • b := by
  have t := Row.reflect r
  change Row (pull (pull c (filling C D).right) (filling C D).r) _ _ at t
  rw [← overlap,neg_neg] at t
  exact Row.unique l t

/-- The cocycle classes with arbitrary coefficients G on a filling
are parametrized by the elements of G killed by n. The coordinate
is measured at the specified torus in the filled space. -/
structure Cyclic (i : Torus → X) (x : V) (n : ℤ) : Prop where
  primitive : Primitive x
  restrict : ∀ {G : Type} [AddCommGroup G] {c : Cochain X G}, Closed c →
    ∃ a : G, Traces i x c a ∧ n • a = 0 ∧ (a = 0 → Exact c)
  extend : ∀ {G : Type} [AddCommGroup G] (a : G), n • a = 0 →
    ∃ c : Cochain X G, Closed c ∧ Traces i x c a

variable {i : Torus → X} {n : ℤ}

theorem Cyclic.exact_iff (P : Cyclic i x n) (hi : Continuous i)
    {c d : Cochain X G} {a b : G} (h : Closed c) (k : Closed d)
    (p : Traces i x c a) (q : Traces i x d b) :
    Exact (c-d) ↔ a = b := by
  constructor
  · intro e
    exact p.unique (q.congr hi e) P.primitive
  rintro rfl
  obtain ⟨g,u,_,v⟩ := P.restrict (h.sub k)
  exact v ((u.unique (p.sub q) P.primitive).trans (sub_self _))

theorem Cyclic.unit (P : Cyclic i x n) (u : V.UnitVal n) {c : Cochain X G}
    (h : Closed c) : Exact c := by
  obtain ⟨a,_,t,e⟩ := P.restrict h
  apply e
  rcases u with rfl|rfl <;> simpa using t

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

theorem filling_cyclic (p : Profile C.port x) (q : Profile D.port y) :
    Cyclic ((filling C D).left ∘ C.port) x (x.pair y) where
  primitive := p.primitive
  restrict := by
    intro G _ c h
    obtain ⟨a,l,u⟩ := p.restrict (h.pullback (filling C D).left_continuous)
    obtain ⟨b,r,v⟩ := q.restrict (h.pullback (filling C D).right_continuous)
    obtain ⟨w,z⟩ := matching l r
    refine ⟨a,l,(matching_iff q.primitive a).mpr ⟨b,w,z⟩,fun e => ?_⟩
    refine (exact_sewn _).mpr ⟨u e,v (q.primitive.inject ?_ ?_)⟩
    · rw [← z,e,smul_zero,smul_zero]
    rw [← w,e,smul_zero,neg_zero,smul_zero]
  extend := by
    intro G _ a e
    obtain ⟨b,w,z⟩ := (matching_iff q.primitive a).mp e
    obtain ⟨c,h,l⟩ := p.extend a
    obtain ⟨d,k,r⟩ := q.extend b
    have t : Exact (pull c (filling C D).l - pull d (filling C D).r) :=
      (Row.exact_iff l (Row.reflect r)).mpr ⟨by rw [neg_neg,w],z⟩
    obtain ⟨f,s,u,_⟩ := sew (filling C D) h k t
    exact ⟨f,s,l.congr C.embedding.continuous u⟩

end Jones.Arborescent.Pillow.Geometry.Periods
