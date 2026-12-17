import ArborescentTopology.SphereDisks

/-!
# Simple connectivity, local extension and vanishing periods on the cutting sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Graph SumBall

theorem disk_extension : LocalExtension disks.Space := by
  obtain ⟨e,l,r⟩ := disk_model
  let d (u : disks.Space) := (e u).val.2
  have t : Continuous d := by unfold d;fun_prop
  apply extend_sewn diamond_extension diamond_extension angle_extension t
  · intro x h
    rcases disks.sides x with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,rfl⟩
    simp [d,r,dome,sign] at h
    obtain ⟨a,rfl⟩ := (rim_boundary y).mp (by linarith [(norm_bounds y).2])
    exact ⟨_,disks.seam a⟩
  intro x h
  rcases disks.sides x with ⟨y,rfl⟩|⟨y,rfl⟩
  · simp [d,l,dome,sign] at h
    obtain ⟨a,rfl⟩ := (rim_boundary y).mp (by linarith [(norm_bounds y).2])
    exact ⟨_,(disks.seam a).symm⟩
  exact ⟨_,rfl⟩

def diskSphere : disks.Space ≃ₜ Boundary := (disk_model.choose).trans double_square.choose.symm

theorem boundary_extension : LocalExtension Boundary :=
  disk_extension.retract diskSphere.continuous diskSphere.symm.continuous diskSphere.apply_symm_apply

theorem boundary_paths : PathConnectedSpace Boundary :=
  projection.surjective.pathConnectedSpace projection.continuous

theorem boundary_simple : SimplyConnectedSpace Boundary := by
  have := boundary_paths
  apply Holonomy.simply_connected boundary_extension
  intro G _ c h
  have t := h.pullback diskSphere.continuous
  obtain ⟨_,u⟩ := Holonomy.disk_zero (t.pullback disks.left_continuous)
  obtain ⟨_,v⟩ := Holonomy.disk_zero (t.pullback disks.right_continuous)
  obtain ⟨_,w⟩ := Holonomy.primitive_union disks u v
  have a := w.pullback diskSphere.symm.continuous
  rw [show pull (pull c diskSphere) diskSphere.symm = c by funext x y;simp [pull]] at a
  exact ⟨_,a⟩

theorem boundary_exact {G : Type} [AddCommGroup G] {c : Cochain Boundary G} (h : Closed c) :
    Exact c := by
  have := boundary_simple
  have := boundary_extension.local_paths
  obtain ⟨x⟩ := (inferInstance : Nonempty Boundary)
  rw [exact_iff h x]
  apply MonoidHom.ext
  intro p
  rw [Subsingleton.elim p 1,map_one,map_one]

end Jones.Arborescent.Pillow.Geometry.Comparison
