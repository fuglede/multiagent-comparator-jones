import ArborescentTopology.CableFree

/-!
# Lifting the ambient isotopy for a positive cable radius
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

variable {U : Set Normal} {e : Angle ≃ₜ Angle} {f : Normal → Normal}

namespace Frame

variable {A B : Frame} {H : Isotopy RoundThree}

theorem carry (k : 0 < r) {L : Source → Space} (t : Carries (A.twin r) L) :
    Deforms (A.twin r) L := by
  obtain ⟨H,i,j⟩ := t
  let Z := Brown.embedPt ∘ (A.twin r)
  let B := track H Z
  have g : Embedded B :=
    track_embedded (north_chart.comp (A.twin_cont r)) (north_chart_inj.comp (A.twin_inj k))
  have f : (H.atTime 1).symm Brown.north ∈ freeSpace (A.twin r) := by
    rintro ⟨z,e⟩
    exact Brown.embed_ne (L z) ((j z).symm.trans ((H.atTime 1).eq_symm_apply.mp e))
  have a := A.free k f
  let u := fun t => H.atTime t (a.somePath t)
  have c : Continuous u := H.forward.comp (continuous_id.prodMk a.somePath.continuous)
  have d (t) : u t ∉ range (B t) := by
    rintro ⟨z,e⟩
    exact a.somePath_mem t ⟨z,(H.atTime t).injective e⟩
  have l : u 0 = Brown.north := (i _).trans a.somePath.source
  have m : u 1 = Brown.north := by
    unfold u
    rw [a.somePath.target,Homeomorph.apply_symm_apply]
  exact ⟨_,g.project c d,projected_at l (funext fun z => i (Z z)),projected_at m (funext j)⟩

def moved (A B : Frame) (H : Isotopy RoundThree) (e : Angle ≃ₜ Angle) (r) :=
  linkMap (B.axis ∘ e) (B.place ∘ A.coordinates B H ∘ sideCurve r)

theorem Matches.carry (p : Matches A B H e) (i : ∀ x, H.atTime 0 x = x)
    (k : 0 < r) (g : Room (A.overlap B H) r) :
    Deforms (A.twin r) (A.moved B H e r) := by
  refine Frame.carry k ⟨H,i,?_⟩
  rintro ⟨_|_,z⟩
  · exact p z
  exact (read_back (g _ ⟨k.le,le_rfl⟩ (-z))).symm

theorem Matches.compare (p : Matches A B H e) (i : ∀ x, H.atTime 0 x = x)
    (k : 0 < r) (g : Room (A.overlap B H) r)
    (h : Reaches (A.overlap B H) r (A.coordinates B H)) (u : 0 < s) :
    Deforms (A.twin r) (B.twin s ∘ simultaneous e) := by
  have t := B.deform (p.transition.parallel g k h u) e
  rw [show B.twin s = linkMap B.axis (B.place ∘ sideCurve s) from rfl,← linkMap_parameter]
  exact (p.carry i k g).trans t

theorem Matches.transfer {d : ℝ} (p : Matches A B H e) (i : ∀ x, H.atTime 0 x = x)
    (k : 0 < r) (g : Room (A.overlap B H) r)
    (h : Reaches (A.overlap B H) r (A.coordinates B H)) (u : 0 < s) (v : 0 < d) :
    ∃ b, Deforms (A.twin d) (B.twin s ∘ direction b) :=
  remove_parameter e ((A.resize v k).trans (p.compare i k g h u)) (B.twin_cont s) (B.twin_inj u)

end Frame

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
