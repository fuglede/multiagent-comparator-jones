import ArborescentTopology.NormalCircle

/-!
# Boundary detection of transport on a solid torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient

attribute [local instance] Branched.two_pos

variable {G : Type} [Group G]

theorem disk_zero {c : Cochain Diamond G} (h : Flat c) : ∃ f, Primitive c f := by
  let F : C(I × Diamond,Diamond) := ⟨_,contract_continuous⟩
  have t := h.contract F central (fun y => Subtype.ext (by
    change (contract 0 y).val = (central : Diamond).val
    simp [contract,central]))
  rw [show (fun y => F (1,y)) = id from funext contract_one] at t
  exact t

theorem solid_zero {c : Cochain Solid G} (h : Flat c)
    {f : Torus → G} (a : Primitive (pull c wall) f) : ∃ g, Primitive c g := by
  let F : C(I × Angle,Solid) := ⟨fun z => (contract (σ z.1) (rim 0),z.2),
    (contract_continuous.comp ((continuous_symm.comp continuous_fst).prodMk
      continuous_const)).prodMk continuous_snd⟩
  have l : (fun y => F (0,y)) = wall ∘ (fun y => (0,y)) := by
    funext y
    change (contract (σ 0) (rim 0),y) = (rim 0,y)
    rw [symm_zero,contract_one]
  have r : (fun y => F (1,y)) = Periods.core := by
    funext y
    exact Prod.ext (Subtype.ext (by
      change (contract (σ 1) (rim 0)).val = central.val
      simp [contract,central])) rfl
  have b : Primitive (pull c (fun y => F (0,y))) (fun y => f (0,y)) := by
    rw [l]
    exact a.pullback (continuous_const.prodMk continuous_id)
  obtain ⟨g,t⟩ := h.move F b
  rw [r] at t
  let H : C(I × Solid,Solid) := ⟨fun z => (contract z.1 z.2.1,z.2.2),
    (contract_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      continuous_snd.snd⟩
  have v := t.pullback (continuous_snd (X := Diamond))
  have p : Periods.core ∘ Prod.snd (α := Diamond) = fun y => H (0,y) := by
    funext y
    exact Prod.ext (Subtype.ext (by
      change central.val = (contract 0 y.1).val
      simp [contract,central])) rfl
  have e := h.move H (f := g ∘ Prod.snd) (by rw [← p]; exact v)
  rw [show (fun y => H (1,y)) = id from funext fun y => Prod.ext (contract_one _) rfl] at e
  exact e

end Jones.Arborescent.Pillow.Geometry.Holonomy
