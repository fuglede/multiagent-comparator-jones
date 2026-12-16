import ArborescentTopology.FillingOrders

/-!
# Preferred meridian and longitude frames on two actual exteriors
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Jones.Arborescent.Boundary (det glue vec)
attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B} {x y m : V}

theorem Traces.reverse {G : Type} [AddCommGroup G] {c : Cochain X G} {a : G}
    (h : Traces C.port x c a) : Traces C.port (x.sign (-1)) c (-a) := by
  simpa [Traces,V.sign] using h

theorem Profile.reverse (h : Profile C.port x) : Profile C.port (x.sign (-1)) where
  primitive := by
    obtain ⟨i,j,e⟩ := h.primitive
    exact ⟨-i,-j,by simpa [V.sign] using e⟩
  restrict t := by
    obtain ⟨a,p,q⟩ := h.restrict t
    exact ⟨_,p.reverse,fun e => q (neg_eq_zero.mp e)⟩
  extend a := by
    obtain ⟨c,p,q⟩ := h.extend (-a)
    exact ⟨c,p,by simpa using q.reverse⟩

/-- The basis is measured on the inclusion into the exterior, and
its meridian is realized by a solid-torus cap with trivial first quotient. -/
structure Framing (C : TangleCover X A) (m x : V) : Prop where
  basis : det m x = 1
  inclusion : ∀ z, Coordinates C.embedding.continuous x z
  filling : ∃ E : Cap m.dual, ∀ u, Subsingleton (First (filled C E).Space u)

variable [CompactSpace X] [T2Space X]

theorem Profile.frame (h : Profile C.port x) (l : LocalExtension X)
    (e : det m x = 1) : Framing C m x := by
  have := C.connected
  have p : Primitive m := ⟨x.p,-x.q,by unfold det at e;grind⟩
  obtain ⟨E⟩ := p.dual.cap
  have r : V.UnitVal (x.pair m.dual) := .inl ((dual_pair _ _).trans e)
  exact ⟨e,h.coordinates _ l,⟨E,filling_unit h l E.profile solid_extension r⟩⟩

def across (g : M.Marking) := compose reflection g

def leftMeridian (g : M.Marking) (y : V) := glue g.linearPart y

def rightMeridian (g : M.Marking) (x : V) := (glue g.linearPart.adj x).sign (-1)

theorem swap_basis (g : M.Marking) (h : g.linearPart.det = 1) (e : x.pair (g.linearPart.act y) = 1) :
    det (leftMeridian g y) x = 1 ∧ det (rightMeridian g x) (y.sign (-1)) = 1 ∧
    ∀ a b, (across g).linearPart.act (vec (rightMeridian g x) (y.sign (-1)) a b) =
      vec (leftMeridian g y) x b a := by
  obtain ⟨u,v,t⟩ := Jones.Arborescent.Boundary.splice g.linearPart x y _ _ h
    (covector_order x) (covector_order y) e
  refine ⟨u.basis,?_,?_⟩
  · simpa [rightMeridian,det,V.sign] using v.basis
  intro a b
  rw [← show glue g.linearPart (vec (glue g.linearPart.adj x) y a b) =
    vec (leftMeridian g y) x b a from t a b]
  apply V.eq <;> simp only [rightMeridian,across,compose,reflection,vec,glue,
    M.mul,M.act,V.sign,V.dual] <;> ring

omit [CompactSpace X] [T2Space X] in
theorem splice_seam (C : TangleCover X A) (D : TangleCover Y B)
    (g : M.Marking) (t : g.linearPart.det = 1) (u : Torus) :
    (filling C (D.marked g t)).left (C.port (lift (across g) u)) =
    (filling C (D.marked g t)).right (D.port u) := by
  have a : lift (across g) u = seam (rechart g t u) := (lift_comp reflection g u).symm
  rw [a,filling_seam]
  have b : seam (seam (rechart g t u)) = rechart g t u := seam.symm_apply_apply _
  rw [b]
  change (filling C (D.marked g t)).right ((D.port ∘ (rechart g t).symm) (rechart g t u)) = _
  rw [Function.comp_apply,Homeomorph.symm_apply_apply]

end Jones.Arborescent.Pillow.Geometry.Periods
