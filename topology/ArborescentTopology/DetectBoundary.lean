import ArborescentTopology.AnnularRepresentation

/-!
# Detecting peripheral loops by integral and noncommutative representations
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient

attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {A B : Set Ball}
    {C : TangleCover X A} {D : TangleCover Y B}

variable {G : Type} [Group G]

variable {v w : V}

section Character

omit [CompactSpace X] [T2Space X]

theorem cyclic_representation (p : Profile C.port v) (i : Bool) (g : G) :
    ∃ a : AtPort C i →* G, a (across C i) = g ^ (-v.p) ∧ a (around C i) = g ^ v.q := by
  obtain ⟨f,x,y⟩ := exterior_winding p C.embedding.continuous i
  let r : AtPort C i →* G := {
    toFun z := g ^ f (classOf z)
    map_one' := by rw [class_one,map_zero,zpow_zero]
    map_mul' := by intro z t; rw [class_mul,map_add,zpow_add] }
  exact ⟨r,congrArg (g ^ ·) x,congrArg (g ^ ·) y⟩

theorem transverse_representation (p : Profile C.port v) (i : Bool)
    (u : V.UnitVal v.p) {g : G} (t : g ^ v.q = 1) :
    ∃ a : AtPort C i →* G, a (across C i) = g ∧ a (around C i) = 1 := by
  obtain ⟨a,x,y⟩ := cyclic_representation p i (g ^ (-v.p))
  have e : -v.p * -v.p = 1 := by rcases u with h|h <;> norm_num [h]
  exact ⟨a,by rw [x,← zpow_mul,e,zpow_one],
    by rw [y,← zpow_mul,mul_comm,zpow_mul,t,one_zpow]⟩

theorem detect (p : Profile C.port v) (d : v.q ≠ 0)
    (a : AtPort C false →* G) (t : a (around C false) = 1)
    (f : ∀ k : ℤ, a (across C false) ^ k = 1 → k = 0) : Injects C.embedding.continuous := by
  apply port_injective
  apply (injective_iff_map_eq_one _).mpr
  intro z h
  obtain ⟨i,j,rfl⟩ := torus_word false z
  rw [map_mul,map_zpow,map_zpow] at h
  change across C false ^ i * around C false ^ j = 1 at h
  have b := congrArg a h
  rw [map_mul,map_zpow,map_zpow,map_one,t,one_zpow,mul_one] at b
  rw [f _ b,zpow_zero,one_mul] at h ⊢
  obtain ⟨w,_,r⟩ := exterior_winding p C.embedding.continuous false
  change w (classOf (around C false)) = v.q at r
  have e := congrArg (fun z => w (classOf z)) h
  simp only [class_zpow,map_zsmul,r,class_one,map_zero,zsmul_eq_mul,Int.cast_id] at e
  rw [(mul_eq_zero.mp e).resolve_right d,zpow_zero]

end Character

theorem detect_pair (s : LocalExtension X) (t : LocalExtension Y)
    (p : Profile C.port v) (q : Profile D.port w)
    (u : V.UnitVal v.p) (z : V.UnitVal w.p)
    (h : Profile (horizontal_sum C D).port (v.sum w)) (d : (v.sum w).q ≠ 0)
    {g l : G} (i : g ^ v.q = 1) (j : l ^ w.q = 1)
    (e : ∀ k : ℤ, (l*g) ^ k = 1 → k = 0) :
    Injects (horizontal_sum C D).embedding.continuous := by
  obtain ⟨a,x,r⟩ := transverse_representation p true u i
  obtain ⟨b,y,m⟩ := transverse_representation q false z j
  obtain ⟨c,k,n⟩ := annular_representation s t a b (r.trans m.symm)
  rw [y,x] at k
  exact detect h d c (n.trans r) (by rwa [k])

/-- On a sum along meridional annuli we retain an injective peripheral
representation by sending the second group to the first meridian. -/
theorem detect_sum (s : LocalExtension X) (t : LocalExtension Y)
    (p : Injects C.embedding.continuous) (q : Profile D.port ⟨1,0⟩) :
    Injects (horizontal_sum C D).embedding.continuous := by
  obtain ⟨b,y,m⟩ := cyclic_representation q false (around C true)
  rw [neg_zero,zpow_zero] at y
  rw [zpow_one] at m
  obtain ⟨c,k,n⟩ := annular_representation (C := C) s t (MonoidHom.id _) b m.symm
  rw [y,one_mul,MonoidHom.id_apply] at k
  rw [MonoidHom.id_apply] at n
  apply port_injective
  apply (injective_iff_map_eq_one _).mpr
  intro z h
  obtain ⟨i,j,rfl⟩ := torus_word false z
  rw [map_mul,map_zpow,map_zpow] at h
  change across _ false ^ i * around _ false ^ j = 1 at h
  have b := congrArg c h
  rw [map_mul,map_zpow,map_zpow,map_one,k,n] at b
  have g : portMap C true (horizontal true ^ i * vertical true ^ j) = portMap C true 1 := by
    rw [map_mul,map_zpow,map_zpow,map_one]
    exact b
  obtain ⟨rfl,rfl⟩ := torus_free true (p (side true start) g)
  simp

end Jones.Arborescent.Pillow.Geometry.Holonomy
