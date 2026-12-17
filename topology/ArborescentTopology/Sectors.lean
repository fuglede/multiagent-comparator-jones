import ArborescentTopology.RegularPoint

/-!
# The four local sectors and their complementary regions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch

variable {K : Set RoundThree} {n : ℕ}

namespace LocalCrossing

variable {P : Projection K n} {x y : K}

variable (F : Frame P x y) (e : Angle ≃ₜ K)

open Winding

variable {F : Frame P x y} {r : ℝ} {a b : Bool} {s : ℝ}

def sector (r : ℝ) (i : Bool) := if i then Set.Ioo 0 r else Set.Ioo (-r) 0

theorem sector_connected (h : 0 < r) (i) : IsConnected (sector r i) := by
  cases i
  · exact isConnected_Ioo (neg_neg_of_pos h)
  exact isConnected_Ioo h

theorem sector_open (r i) : IsOpen (sector r i) := by cases i <;> exact isOpen_Ioo

theorem sector_bound (d : s ∈ sector r a) : |s| < r ∧ s ≠ 0 := by
  cases a
  · obtain ⟨l,u⟩ := (show s ∈ Set.Ioo (-r) 0 from d)
    rw [abs_of_neg u]
    exact ⟨by linarith,u.ne⟩
  obtain ⟨l,u⟩ := (show s ∈ Set.Ioo 0 r from d)
  rw [abs_of_pos l]
  exact ⟨u,l.ne'⟩

theorem sector_cases (h : |s| < r) (d : s ≠ 0) : ∃ b, s ∈ sector r b := by
  obtain ⟨l,u⟩ := abs_lt.mp h
  rcases lt_or_gt_of_ne d with m|m
  · exact ⟨false,l,m⟩
  exact ⟨true,m,u⟩

def quad (r : ℝ) (a b : Bool) := sector r a ×ˢ sector r b

/-- No disjointness of opposite sectors is assumed. -/
structure Sectors (F : Frame P x y) (r : ℝ) where
  pos : 0 < r
  small : r < 1
  valid : ∀ u : Plane, |u.1| < r → |u.2| < r → F.Valid u
  zone : Bool → Bool → Set Boundary
  room : ∀ a b, zone a b ∈ rooms P.shadow
  include_quad : ∀ a b, Set.MapsTo F.put (quad r a b) (zone a b)

theorem Frame.sectors (F : Frame P x y) (e : Angle ≃ₜ K) (d : x ≠ y) :
    ∃ r, Nonempty (Sectors F r) := by
  obtain ⟨r,h,u,v⟩ := F.square e d
  have t (a b) : ∃ U ∈ rooms P.shadow, Set.MapsTo F.put (quad r a b) U := by
    have j (z) (l : z ∈ quad r a b) : F.Valid z := v _ (sector_bound l.1).1 (sector_bound l.2).1
    have p : IsConnected (F.put '' quad r a b) :=
      ((sector_connected h a).prod (sector_connected h b)).image _
        (fun z k => (show ContinuousAt F.put z from (j _ k).2.1.le).continuousWithinAt)
    have m : F.put '' quad r a b ⊆ P.shadowᶜ := by
      rintro _ ⟨z,k,rfl⟩
      exact F.off (j _ k) (sector_bound k.1).2 (sector_bound k.2).2
    obtain ⟨w,i⟩ := p.nonempty
    refine ⟨_,room (P.shadow_closed ⟨e⟩) (m i),?_⟩
    exact fun z l => p.isPreconnected.subset_connectedComponentIn i m ⟨z,l,rfl⟩
  choose zone g k using t
  exact ⟨r,⟨h,u,v,zone,g,k⟩⟩

end LocalCrossing

end Jones.Arborescent.Pillow.Geometry.Screen
