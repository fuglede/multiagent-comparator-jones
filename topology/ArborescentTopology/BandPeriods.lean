import ArborescentTopology.SpherePeriods

/-!
# Matching two sheet labelings on a collar by vanishing periods on the cutting sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

variable {S G : Type} [TopologicalSpace S] [AddCommGroup G]

theorem band_exact {c : Cochain Band G} (h : Closed c) (k : Exact (pull c atWall)) :
    Exact c := by
  obtain ⟨f,p⟩ := k
  let l : Torus → Sheet c := fun x => ⟨atWall x,f x⟩
  have a : Continuous l :=
    Sheet.continuous (show Continuous atWall from continuous_const.prodMk continuous_id) p
  let e : C(Torus,Sheet c) := ⟨l,a⟩
  let F : C(I × Torus,Band) := ⟨fun z => (σ z.1,z.2),by fun_prop⟩
  have u (x) : F (0,x) = Sheet.base (e x) := Prod.ext (by simp [F,e,l,atWall]) rfl
  let H := (Sheet.cover h).liftHomotopy F e u
  have t := Sheet.potential h H.continuous
  rw [(Sheet.cover h).liftHomotopy_lifts F e u] at t
  have j := t.pullback F.continuous
  change Potential (pull c (F ∘ F)) _ at j
  have b : (F ∘ F) = id := by funext z;simp [F]
  rw [b] at j
  exact ⟨_,j⟩

theorem band_potential {U : Set S} {c : Cochain S G} (h : LocallyClosed U c)
    {e : Band → S} (a : Continuous e) (j : ∀ z, e z ∈ U) (t : ∀ z, e (reflectBand z) = e z)
    {p : Boundary → S} (l : Continuous p) (m : ∀ z, p z ∈ U)
    {b : Torus → Boundary} (k : Continuous b) (w : ∀ z, e (atWall z) = p (b z)) :
    ∃ f, Potential (pull c e) f ∧ ∀ z, f (reflectBand z) = f z := by
  have r : Exact (pull (pull c e) atWall) := by
    change Exact (pull c (e ∘ atWall))
    rw [show e ∘ atWall = p ∘ b from funext w]
    obtain ⟨v,u⟩ := boundary_exact (h.pullback l m)
    exact ⟨_,u.pullback k⟩
  obtain ⟨f,u⟩ := band_exact (h.pullback a j) r
  refine ⟨f,u,fun z => ?_⟩
  have d : Continuous reflectBand := by unfold reflectBand;fun_prop
  have b := displacement u reflectBand d t z (1,0)
  rw [show reflectBand (1,0) = (1,0) by simp [reflectBand],sub_self] at b
  exact sub_eq_zero.mp b

end Jones.Arborescent.Pillow.Geometry.Comparison
