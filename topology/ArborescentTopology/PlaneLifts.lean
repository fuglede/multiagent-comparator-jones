import ArborescentTopology.SeriesDisk
import ArborescentTopology.RemovePole

/-!
# Lifting all angle maps on a compact nonseparating plane set
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

variable {H : Set Plane}

/-- The lift can be defined on the entire plane. The equation is only required on H. -/
def Logs (H : Set Plane) :=
  ∀ f : Plane → Angle, ContinuousOn f H → ∃ v : Plane → ℝ, Continuous v ∧ ∀ x ∈ H, phase (v x) = f x

theorem point_log (k : IsCompact H) (c : IsConnected Hᶜ) {p : Plane} (m : p ∉ H) :
    ∃ v : Plane → ℝ, Continuous v ∧ ∀ x ∈ H, phase (v x) = arg (x-p) := by
  obtain ⟨r,l⟩ := k.bddAbove_image (continuous_fst (Y := ℝ)).continuousOn
  have b (x) (hx : x ∈ H) : x.1 ≤ r := l ⟨x,hx,rfl⟩
  let t (x : Plane) := (min x.1 r,x.2)
  let q : Plane := (r+1,0)
  have a : q ∉ H := fun w => (lt_add_one r).not_ge (b q w)
  have j := (k.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp c).joinedIn q a p m
  have f : Continuous (fun x => arg (t x-q)) := by
    have d : Continuous (fun x => t x-q) := by unfold t;fun_prop
    apply continuous_iff_continuousAt.mpr
    intro x
    have n : t x ≠ q := fun e => (lt_add_one r).not_ge
      ((congrArg Prod.fst e).symm.le.trans (min_le_right x.1 r))
    exact (arg_cont (sub_ne_zero.mpr n)).comp (f := fun z => t z-q) d.continuousAt
  obtain ⟨u,v,w⟩ := plane_log f
  let P (z : I × H) := z.2.val - j.somePath z.1
  have y : Continuous P := (continuous_subtype_val.comp continuous_snd).sub
    (j.somePath.continuous.comp continuous_fst)
  have z (x) : P x ≠ 0 := sub_ne_zero.mpr (fun e => j.somePath_mem x.1 (e ▸ x.2.prop))
  let F : C(I × H,Angle) := ⟨arg ∘ P,continuous_iff_continuousAt.mpr
    fun x => (arg_cont (z x)).comp y.continuousAt⟩
  let g : C(H,ℝ) := ⟨u ∘ Subtype.val,v.comp continuous_subtype_val⟩
  have e (x) : F (0,x) = phase (g x) := by
    change arg (x.val - j.somePath 0) = phase (u x.val)
    rw [w,j.somePath.source,show t x.val = x.val from Prod.ext (min_eq_left (b x.val x.prop)) rfl]
  let L := circle_cover.liftHomotopy F g e
  let G : C(H,ℝ) := ⟨fun x => L (1,x),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨h,r⟩ := ContinuousMap.exists_extension k.isClosed.isClosedEmbedding_subtypeVal G
  refine ⟨h,h.continuous,fun x d => ?_⟩
  have s : phase (L (1,⟨x,d⟩)) = arg (x-j.somePath 1) :=
    congrFun (circle_cover.liftHomotopy_lifts F g e) (1,⟨x,d⟩)
  rw [show h x = L (1,⟨x,d⟩) from DFunLike.congr_fun r ⟨x,d⟩,s,j.somePath.target]

theorem logs (k : IsCompact H) (c : IsConnected Hᶜ) : Logs H := by
  intro f d
  apply by_poles k d (fun h => ∃ v : Plane → ℝ, Continuous v ∧ ∀ x ∈ H, phase (v x) = h x)
  · exact fun u v => ⟨u,v,fun _ _ => rfl⟩
  · rintro _ _ m ⟨u,v,w⟩
    exact ⟨u,v,fun x a => (w x a).trans (m a)⟩
  rintro h x n _ m ⟨u,v,w⟩
  obtain ⟨a,b,t⟩ := point_log k c m
  refine ⟨fun z => u z + n • a z,v.add (b.zsmul n),fun z e => ?_⟩
  change phaseMap (_ + _) = _
  rw [map_add,map_zsmul]
  exact congrArg₂ (· + ·) (w z e) (congrArg (n • ·) (t z e))

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
