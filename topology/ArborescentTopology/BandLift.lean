import ArborescentTopology.BandPeriods

/-!
# Equivariant transport of an embedded torus collar between two branched covers
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [T2Space S]
    {τ : X → X} {ρ : Y → Y} {r : X → S} {s : Y → S} {K L U : Set S} {y : S}
    (C : Colors r τ K) (D : Colors s ρ L)

include C D in
theorem lift_band (a : Standard τ) (b : Standard ρ)
    (o : IsOpen U) (v : ∀ z ∈ U, z ∈ K ↔ z ∈ L)
    {i : Band → X} (k : IsEmbedding i) (j : ∀ z, r (i z) ∈ U)
    (t : ∀ z, i (reflectBand z) = τ (i z))
    {p : Boundary → S} (l : Continuous p) (m : ∀ z, p z ∈ U)
    {q : Torus → Boundary} (n : Continuous q) (w : ∀ z, r (i (atWall z)) = p (q z)) :
    ∃ d : Band → Y, IsEmbedding d ∧ (∀ z, s (d z) = r (i z)) ∧
      ∀ z, d (reflectBand z) = ρ (d z) := by
  let e := r ∘ i
  have E : Continuous e := C.branch.quotient.continuous.comp k.continuous
  have u (z) : e (reflectBand z) = e z :=
    (congrArg r (t z)).trans (C.branch.over _)
  have g (y : S) (h : y ∈ U) : ∃ f, Germ Kᶜ (C.c - D.c) f y :=
    germ_compare C D a b ((show ∀ᶠ z in 𝓝 y, z ∈ U from o.mem_nhds h).mono v)
  obtain ⟨c,h,H⟩ := extend_open (access C.branch a) (complement_open C.branch) o g
  obtain ⟨f,A,B⟩ := band_potential h E j u l m n w
  choose d R N using fun z => D.point (e z) (C.label (i z) - f z)
  have R' : s ∘ d = e := funext R
  have V (z) : e z ∈ K ↔ e z ∈ L := v _ (j z)
  have M (x y) (s : e x = e y) : f x = f y := by
    rcases (C.branch.orbit _ _).mp s with a|a
    · rw [k.injective a]
    rw [k.injective (a.trans (t y).symm),B]
  have inj : Function.Injective d := by
    intro x y g
    have H := (R x).symm.trans ((congrArg s g).trans (R y))
    apply k.injective
    apply C.select_label _ _ H
    intro p
    have r : e y ∉ L := mt (V y).mpr p
    have u := N x (by rwa [H])
    rw [g,N y r,M x y H] at u
    exact (sub_left_inj.mp u).symm
  have D' : Continuous d := by
    apply D.continuous (R'.symm ▸ E)
    intro x y
    rw [R] at y
    have i' : e x ∉ K := mt (V x).mp y
    have a' : PotentialAt (pull (C.c-D.c) e) f x := by
      filter_upwards [E.continuousAt.eventually (H _ (j x) i'),A x] with z h r
      exact h.symm.trans r
    have t' := ((C.records _ i').pullback k.continuous.continuousAt rfl).sub a'
    rw [show pull (pull C.c r) i - pull (C.c-D.c) e = pull D.c e from
      funext fun _ => funext fun _ => sub_sub_cancel _ _] at t'
    rw [R']
    apply t'.congr
    filter_upwards [E.continuousAt.eventually ((complement_open D.branch).mem_nhds y)]
      with z h
    exact (N z h).symm
  refine ⟨d,(D'.isClosedEmbedding inj).isEmbedding,R,fun z => ?_⟩
  apply D.select_label
  · rw [D.branch.over,R,R,u]
  intro y
  rw [D.branch.over,R] at y
  rw [N _ (by rwa [u]),t,B,C.change _ (mt (V z).mp y),D.change _ (by rwa [R]),N _ y,
    add_sub_right_comm]

end Jones.Arborescent.Pillow.Geometry.Comparison
