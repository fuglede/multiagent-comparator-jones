import ArborescentTopology.PolarBlock

/-!
# Unwinding the punctured neighborhood of a branch axis
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

abbrev Radius := Set.Ioi (0:I)
abbrev Domain := (Radius × I) × ℝ

def start : Domain := ((⟨1,show (0:I) < 1 from zero_lt_one⟩,0),0)

theorem radius_connected : ConnectedSpace Radius :=
  isConnected_iff_connectedSpace.mp ⟨⟨1,show (0:I) < 1 from zero_lt_one⟩,isPreconnected_Ioi⟩

attribute [local instance] radius_connected

def spiral (z : Domain) : Block := polar ((z.1.1.val,z.1.2),phase z.2)

theorem spiral_nhds (z : Domain) : map spiral (𝓝 z) = 𝓝 (spiral z) := by
  let f : Domain → (Radius × I) × Angle := Prod.map id phase
  let g : (Radius × I) × Angle → Cylinder := Prod.map (Prod.map Subtype.val id) id
  have a : IsOpenQuotientMap f := IsOpenQuotientMap.id.prodMap phase_quotient
  have b : IsOpenEmbedding g :=
    (isOpen_Ioi.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id).prodMap IsOpenEmbedding.id
  change map (polar ∘ g ∘ f) (𝓝 z) = 𝓝 (polar (g (f z)))
  rw [← map_map,← map_map,a.map_nhds_eq,b.map_nhds_eq,polar_nhds (y := g (f z)) z.1.1.prop]

theorem spiral_continuous : Continuous spiral :=
  continuous_iff_continuousAt.mpr fun z => (spiral_nhds z).le

theorem spiral_turn (z : Domain) : spiral (z.1,z.2+1) = Charts.flip (spiral z) :=
  polar_flip ((z.1.1.val,z.1.2),phase z.2)

theorem spiral_eq {x y : Domain} (e : spiral x = spiral y) :
    x.1 = y.1 ∧ ∃ k : ℤ, x.2 = y.2 + 2*k := by
  have t := polar_unique (y := ((y.1.1.val,y.1.2),phase y.2))
    (x := ((x.1.1.val,x.1.2),phase x.2)) y.1.1.prop e
  obtain ⟨a,b⟩ := Prod.mk.inj t
  exact ⟨Prod.ext (Subtype.ext (Prod.mk.inj a).1) (Prod.mk.inj a).2,phase_iff.mp b⟩

theorem spiral_free (x : Domain) : Charts.flip (spiral x) ≠ spiral x := by
  rw [← spiral_turn]
  intro e
  obtain ⟨k,t⟩ := (spiral_eq e).2
  have d : (1:ℝ) = 2*k := add_left_cancel t
  have l : (1:ℤ) = 2*k := by exact_mod_cast d
  omega

theorem spiral_range {x : Block} : x ∈ Set.range spiral ↔ Charts.flip x ≠ x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact spiral_free z
  intro t
  obtain ⟨⟨⟨r,s⟩,a⟩,rfl⟩ := polar_onto x
  have u : 0 < r := by
    by_contra! h
    obtain rfl := le_antisymm h bot_le
    exact t (by simp [polar,Charts.flip,oppositeDisk,contract])
  obtain ⟨v,rfl⟩ := phase_quotient.surjective a
  exact ⟨((⟨r,u⟩,s),v),rfl⟩

end Jones.Arborescent.Pillow.Geometry.Comparison
