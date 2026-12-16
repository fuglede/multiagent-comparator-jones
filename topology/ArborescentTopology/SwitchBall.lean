import ArborescentTopology.BandLinking

/-!
# The switch is supported in a single embedded ball in the two fillings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Ribbon

open Topology unitInterval Patch SumBall Diagram

open Three EvenFillings

attribute [local irreducible] Ball.pt Ball.act hem SumBall.embed

def quarter := Screen.lift M.turn ⟨0,1⟩
def intoRight := (Ball.coneMap reflect) ∘ quarter ∘ quarter ∘ quarter
def site := round ∘ hem true ∘ intoRight
def place := site ∘ embed true

theorem site_embedding : IsEmbedding site := by
  obtain ⟨H,e⟩ := Screen.lift_homeo (show M.turn.det = 1 by rfl) ⟨0,1⟩
  have a : IsEmbedding quarter := by rw [quarter,← e];exact H.isEmbedding
  exact round.isEmbedding.comp ((hem_embedding true).comp
    ((Ball.coneMap reflect).isEmbedding.comp (a.comp (a.comp a))))

theorem place_embedding : IsEmbedding place := site_embedding.comp (embed_embedding true)

theorem right_boundary (x : Ball) (h : ∃ p, Ball.pt 1 p = intoRight x) :
    ∃ p, Ball.pt 1 p = x := by
  obtain ⟨⟨t,p⟩,rfl⟩ := Ball.pt_onto x
  obtain ⟨q,e⟩ := h
  simp only [intoRight,Function.comp_apply,quarter,Screen.lift_pt,Ball.coneMap_pt] at e
  exact ⟨p,congrArg (fun r => Ball.pt r p) (Ball.pt_eq.mp e).1⟩

def first : Diagram := .sum .horizontal (.tile true)
def frame (x : Diagram) := (first.sum x).turn.turn.turn

def rest (d : Diagram) :=
  round '' (hem false '' d.realize) ∪ site '' (embed false '' first.realize)

theorem framed (d x : Diagram) :
    d.close (frame x) = rest d ∪ place '' x.realize := by
  change round '' (hem false '' d.realize ∪ hem true ''
    (Ball.coneMap reflect '' (quarter '' (quarter '' (quarter ''
      (embed false '' first.realize ∪ embed true '' x.realize)))))) = _
  simp only [rest,place,site,intoRight,Set.image_union,Set.image_image,Function.comp_def,
    Set.union_assoc]

theorem outside (d : Diagram) (x : Ball) (h : place x ∈ rest d) : ∃ p, Ball.pt 1 p = x := by
  rcases h with ⟨_,⟨y,_,rfl⟩,e⟩ | ⟨_,⟨y,_,rfl⟩,e⟩
  · have u := hem_eq.mp (round.injective e.symm)
    exact embed_boundary true x (right_boundary _ (u.2.resolve_left (by decide)))
  obtain ⟨p,_,a⟩ := (embed_meet y x).mp (site_embedding.injective e)
  exact ⟨_,a.symm⟩

theorem band_switch (d : Diagram) (i : Bool) :
    d.close (box i) = rest d ∪ {x | ∃ b t, place (strip i (t,bit b)) = x} := by
  rw [show box i = frame (.tile i) by cases i <;> rfl,framed]
  change rest d ∪ place '' crossing i = _
  rw [strip_edges]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨b,t,rfl⟩,rfl⟩
    exact ⟨b,t,rfl⟩
  rintro ⟨b,t,rfl⟩
  exact ⟨_,⟨b,t,rfl⟩,rfl⟩

theorem band_free (d : Diagram) (i : Bool) (t r : I) (a : t ≠ 0) (b : t ≠ 1) :
    place (strip i (t,r)) ∉ rest d := by
  intro h
  exact ((strip_boundary i t r).mp (outside _ _ h)).elim a b

theorem switch_resolution (d : Diagram) (h : d.raw.vec = ⟨1,0⟩) (i : Bool) :
    resolved (box i) (Flow.mate (d.wires.arrows (box i).wires)) =
      (Diagram.sum (.sum .horizontal .vertical) .vertical).turn.turn.turn := by
  rw [horizontal_wires h]
  cases i <;> rfl

theorem site_corner (a b : Bool) : intoRight (corner (a,b)) = corner (b,a) := by
  have t (z : Port) : quarter (corner z) = corner (spin z) := by
    rw [quarter,corner,Screen.lift_pt,spin_mark]; rfl
  simp only [intoRight,Function.comp_apply,t]
  cases a <;> cases b <;> exact (reflection_arrow arrows _ _).1

theorem rest_meets (d e : Diagram) (x : Ball) (h : place x ∈ rest d) : x ∈ e.realize := by
  have a : embed true x ∈ (first.sum e).realize := by
    rcases h with ⟨_,⟨y,m,rfl⟩,k⟩ | ⟨_,⟨y,m,rfl⟩,k⟩
    · obtain ⟨u,v⟩ := hem_eq.mp (round.injective k)
      obtain ⟨p,rfl⟩ := v.resolve_left (by decide)
      obtain ⟨⟨b,c⟩,rfl⟩ := (boundary_endpoints _ _).mp m
      have j : corner (c,b) = embed true x := by
        apply site_embedding.injective
        exact congrArg (round ∘ hem true) ((site_corner _ _).trans u)
      rw [← j]
      exact (boundary_endpoints _ _).mpr ⟨_,rfl⟩
    exact Or.inl ⟨y,m,site_embedding.injective k⟩
  rcases a with ⟨y,m,k⟩ | ⟨y,m,k⟩
  · obtain ⟨p,rfl,rfl⟩ := (embed_meet _ _).mp k
    obtain ⟨⟨a,b⟩,t⟩ := (boundary_endpoints _ _).mp m
    rw [← disk_mark] at t
    obtain ⟨rfl,_⟩ := disk_eq.mp t
    rw [disk_mark]
    exact (boundary_endpoints _ _).mpr ⟨_,rfl⟩
  exact (embed_embedding true).injective k ▸ m

theorem local_knot (d : Diagram) (i : Bool) :
    place ⁻¹' d.close (box i) = crossing i := by
  rw [show box i = frame (.tile i) by cases i <;> rfl,framed]
  ext x
  rw [Set.preimage_union,Set.preimage_image_eq _ place_embedding.injective]
  exact ⟨fun h => h.elim (rest_meets d (.tile i) x) id,Or.inr⟩

theorem band_intersection (d : Diagram) (i : Bool) (z : I × I) :
    place (strip i z) ∈ d.close (box i) ↔ z.2 = 0 ∨ z.2 = 1 := by
  change strip i z ∈ place ⁻¹' d.close (box i) ↔ _
  rw [local_knot,strip_edges]
  constructor
  · rintro ⟨b,t,k⟩
    rw [← (strip_embedding i).injective k]
    cases b
    · exact Or.inl rfl
    exact Or.inr rfl
  rintro (a|a)
  · exact ⟨false,z.1, congrArg (strip i) (Prod.ext rfl a.symm)⟩
  exact ⟨true,z.1,congrArg (strip i) (Prod.ext rfl a.symm)⟩

end Jones.Arborescent.Pillow.Geometry.Ribbon
