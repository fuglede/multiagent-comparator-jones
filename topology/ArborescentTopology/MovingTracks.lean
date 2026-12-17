import ArborescentTopology.PageChange

/-!
# A deformation of finitely many strands extends over the pages
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

variable {N : Type} {loop : Bool} {f g : I → N → Plane}

def plot (f : I → N → Plane) : Pattern := fun t => Set.range (f t)

structure Ends (loop : Bool) (f g : I → N → Plane) : Prop where
  fixed : loop = false → ∀ t, t = 0 ∨ t = 1 → f t = g t
  perm : loop = true → ∃ e : Equiv.Perm N, f 1 = f 0 ∘ e ∧ g 1 = g 0 ∘ e

theorem Tracks.nearby [Finite N] (a : Tracks f) (b : Tracks g) (e : Ends loop f g)
    {r : ℝ} (u : ∀ t, Clear r (f t)) (v : ∀ t i, dist (g t i) (f t i) < r) :
    Carries loop (plot f) (plot g) := by
  let _ := Fintype.ofFinite N
  refine ⟨fun t => (u t).move (v t),⟨a.continuous_move b u v,fun t => (u t).move_bijective (v t),
    fun t _ => (u t).move_rim (v t),?_,?_⟩,?_⟩
  · intro l t p d
    apply Subtype.ext
    change slide r (f t) (g t) _ = _
    rw [e.fixed l t p,slide_refl]
  · intro l d
    obtain ⟨w,h,k⟩ := e.perm l
    apply Subtype.ext
    change slide r (f 0) (g 0) _ = slide r (f 1) (g 1) _
    rw [h,k,slide_relabel]
  intro t d
  change (∃ i, f t i = d.val) ↔ ∃ i, g t i = slide r (f t) (g t) d.val
  exact exists_congr fun i => by
    rw [← ((u t).bijective (v t)).1.eq_iff (a := f t i) (b := d.val),(u t).hits]

structure Deformation (loop : Bool) (H : I → I → N → Plane) : Prop where
  regular : ∀ s, Tracks (H s)
  joint : ∀ i, Continuous fun z : I × I => H z.1 z.2 i
  matching : ∀ s u, Ends loop (H s) (H u)

variable {H : I → I → N → Plane}

theorem Deformation.extend [Finite N] (a : Deformation loop H) (s u : I) :
    Carries loop (plot (H s)) (plot (H u)) := by
  apply isPreconnected_univ.induction₂
    (fun p q => Carries loop (plot (H p)) (plot (H q))) _
    (fun _ _ _ _ _ _ => Carries.trans) (fun _ _ _ _ => Carries.symm)
    (Set.mem_univ s) (Set.mem_univ u)
  intro x _
  rw [nhdsWithin_univ]
  obtain ⟨r,h⟩ := (a.regular x).clear
  have v : ∀ᶠ y in 𝓝 x, ∀ i t, dist (H y t i) (H x t i) < r := by
    apply eventually_all.mpr
    intro i
    apply uniform_open
    · exact isOpen_lt ((a.joint i).dist (((a.regular x).cont i).comp continuous_snd)) continuous_const
    intro t
    rw [dist_self]
    exact (h t).pos
  filter_upwards [v] with y j
  exact (a.regular x).nearby (a.regular y) (a.matching x y) h (fun t i => j i t)

end Jones.Arborescent.Pillow.Geometry.Weave
