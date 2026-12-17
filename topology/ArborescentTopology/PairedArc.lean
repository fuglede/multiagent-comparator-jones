import ArborescentTopology.PairedCore

/-!
# A relative Schoenflies theorem for a ball in the standard unknot
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball SumBall

variable {i : Ball → RoundThree} {A : Set Ball}

theorem core_chart {f : Ball → Ball} (c : CoreMap f) (j : IsEmbedding i)
    (o : IsOpen (i '' (f ⁻¹' Ball.edgeᶜ)))
    (ip : ∀ x, f x ∉ Ball.edge → (i x ∈ meridian ↔ x ∈ A))
    (fp : ∀ x, f x ∉ Ball.edge → f x ≠ origin → (squash (f x) ∈ meridian ↔ x ∈ A))
    {U : Set Ball} (u : IsOpen U) (t : f ⁻¹' {origin} ⊆ U) :
    ∃ z : Space → Ball, IsOpenEmbedding z ∧ Set.range z ⊆ U ∧
      f ⁻¹' {origin} ⊆ Set.range z ∧ ∀ x, z x ∈ A ↔ x ∈ line := by
  obtain ⟨q,h,e,l,a⟩ := extend_core c j o
  obtain ⟨p,pm,d,r⟩ := meridian_point
  obtain ⟨V,v,b⟩ := j.isOpen_iff.mp u
  have g : ∀ x, q x = squash origin → x ∈ V ∩ i '' (f ⁻¹' Ball.edgeᶜ) := by
    intro x z
    obtain ⟨y,rfl⟩ := not_not.mp (mt (l x) (show q x ≠ north by rw [z];exact south_ne))
    have m := (south_iff _).mp ((e y).symm.trans z)
    refine ⟨show y ∈ i ⁻¹' V by rw [b];exact t m, y,?_,rfl⟩
    change f y ∈ Ball.edgeᶜ
    rw [m];exact origin_inside
  have pair (x) (i : q x ≠ north) (r : q x ≠ squash origin) :
      q x ∈ meridian ↔ x ∈ meridian := by
    obtain ⟨x,rfl⟩ := not_not.mp (mt (l x) i)
    rw [e] at i r ⊢
    have b := mt (squash_edge _).mpr i
    rw [ip _ b,fp _ b (mt (south_iff _).mpr r)]
  have sm : squash origin ∈ meridian := (squash_line _ origin_inside).mpr rfl
  obtain ⟨w,n,k,m,wp⟩ := marked_cell h south_ne.symm d r rfl sm pm pair a (v.inter o) g
  choose z m' b' using fun x => (k (show w x ∈ Set.range w from ⟨x,rfl⟩)).2
  have eq : i ∘ z = w := funext b'
  have y : IsOpenEmbedding z := by
    refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨j.continuous_iff.mpr (eq.symm ▸ n.continuous),?_,?_⟩
    · exact Function.Injective.of_comp (show Function.Injective (i ∘ z) by rw [eq];exact n.injective)
    intro T l
    have d := (n.isOpenMap _ l).preimage j.continuous
    rwa [← eq,Set.image_comp,Set.preimage_image_eq _ j.injective] at d
  refine ⟨z,y,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [← b]
    change i (z x) ∈ V
    rw [b']
    exact (k (show w x ∈ Set.range w from ⟨x,rfl⟩)).1
  · intro x r
    obtain ⟨y,u⟩ := m (i x) (by rw [e];exact (south_iff _).mpr r)
    exact ⟨y,j.injective ((b' y).trans u)⟩
  intro x
  rw [← ip _ (m' x),b',wp]

/-- A ball whose interior meets a round unknot in just the specified tangle
has a boundary-relative straightening, provided the tangle is radial at the ends. -/
theorem meridian_straight (s : StandardNear A poles) (j : IsEmbedding i)
    (op : IsOpen (i '' Ball.edgeᶜ))
    (ip : ∀ x, x ∉ Ball.edge → (i x ∈ meridian ↔ x ∈ A)) : Relative A rays := by
  obtain ⟨v, d, k⟩ := s
  obtain ⟨t,y,l⟩ := exists_between d
  let w := pt t (mark (false,false))
  have b : w ∈ A := (k _ y _).mpr ⟨false,rfl⟩
  have m : w ∈ inner t := (level_pt ..).le
  have a : polarCore l ⁻¹' Ball.edgeᶜ = Ball.edgeᶜ :=
    Set.ext (fun x => not_congr (core_edge l x))
  have z : polarCore l ⁻¹' {origin} = inner t := Set.ext (core_zero l)
  have pair := polar_pair l (A := A) (fun _ q => k _ (y.trans q))
  let D : Collapse.Data Ball := {
    q := crush l
    continuous := relevel_continuous (ramp_continuous l) (ramp_zero l)
    center := w
    marked := A
    boundary := Ball.edge
    inside := b
    separated := fun x j r => l.not_ge ((show level x = 1 from j).ge.trans
      ((crush_core l m x).mp r))
    unique := crush_unique l m
    shrink := by
      intro U W o g p n
      simp only [crush_core l m] at g ⊢
      have h : inner t ⊆ Ball.edgeᶜ :=
        fun _ r b => l.not_ge ((show level _ = 1 from b).ge.trans r)
      obtain ⟨f,e,u,s,q⟩ := core_chart (polar_map l) j (by rw [a];exact op)
        (fun x r => ip _ (mt (core_edge _ x).mpr r)) pair (o.inter edge_closed.isOpen_compl)
        (by rw [z];exact fun _ r => ⟨g _ r,h r⟩)
      rw [z] at s
      obtain ⟨H,d,y,v,k⟩ := shrink_marked (inner_compact t) m e s b q p n
      exact ⟨H,d,v,fun x r => y _ (fun j => (u j).2 r),
        fun x r => y _ (fun j => r (u j).1),fun _ r => k r⟩ }
  have fixed (x) (j : x ∈ Ball.edge) : D.q x = x := by
    obtain ⟨p, rfl⟩ := (mem_edge _).mp j
    change crush _ _ = _
    rw [crush_pt, ramp_one]
  obtain ⟨H, f, z⟩ := D.straighten (relevel_onto (ramp_continuous l) (ramp_zero l) (ramp_one l))
    fixed
  exact Relative.of_fixed H (fun p => f _ ((mem_edge _).mpr ⟨p, rfl⟩))
    (z.trans (crush_arc l m b (fun _ j => k _ (y.trans j))))

end Jones.Arborescent.Pillow.Geometry.Brown
