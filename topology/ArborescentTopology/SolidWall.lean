import ArborescentTopology.RimLoop

/-!
# Restriction of the solid-torus double cover to its marked boundary
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

open SumBall Ball
attribute [local instance] two_pos
attribute [local irreducible] slice ringAt pt

theorem disk_ring (i : Bool) (r : I) (v : ℝ) :
    disk i (ringAt r (phase v)) = proj (position i r,v) := by
  obtain ⟨k,l,w⟩ := period_reduce v
  obtain ⟨x,g,e,f⟩ := Disk.angles (a := 2*(v-2*k)) r.prop (by linarith) (by linarith)
  obtain ⟨z,rfl⟩ := sectors_cover g
  have t : angle (sector z) = v-2*k := by rw [angle,f];ring
  have p : z.2.1 = r := Subtype.ext e
  have b := ring_point z
  rw [p,t,show phase (v-2*k) = phase v from phase_iff.mpr ⟨-k,by push_cast;ring⟩] at b
  rw [b,disk_polygon,endProj,e,t]
  exact proj_eq.mpr ⟨⟨0,-k⟩,Or.inl (by simp [period,sub_eq_add_neg])⟩

/-- At the two end disks both signs lie over the same base point. -/
theorem forget_end (b i r a) :
    forget (theta b i r,turnAngle b a) = disk i (ringAt r a) := by
  obtain ⟨v,rfl⟩ := phase_quotient.surjective a
  rw [disk_ring,← forget_wrap]
  cases b
  · exact pillow.over (wrap (position i r,v))
  · rfl

def wall : Torus → Solid := Prod.map rim id

theorem wall_continuous : Continuous wall := rim_continuous.prodMap continuous_id

theorem wall_embedding : IsEmbedding wall :=
  (wall_continuous.isClosedEmbedding (fun _ _ h => Prod.ext (rim_injective (congrArg Prod.fst h))
    (congrArg (fun z : Solid => z.2) h))).isEmbedding

theorem swap_wall (z : Torus) : swap (wall z) = wall (-z) :=
  Prod.ext (rim_neg _).symm rfl

theorem wall_end (b i r a) :
    wall (theta b i r,turnAngle b a) = point b (bit i) r a :=
  Prod.ext (rim_apply _ _ _) rfl

theorem wall_fibre (z : Torus) : solidMap (wall z) = pt 1 (forget z) := by
  obtain ⟨t,a⟩ := z
  obtain ⟨b,i,r,rfl⟩ := theta_onto t
  obtain ⟨d,rfl⟩ : ∃ d, a = turnAngle b d := by
    exact ⟨turnAngle b a,by cases b <;> simp [turnAngle]⟩
  rw [wall_end,solid_point,forget_end,below,slice_end]

theorem wall_range (x : Solid) : (∃ p, pt 1 p = solidMap x) ↔ x ∈ Set.range wall := by
  rw [solid_boundary,rim_boundary]
  exact ⟨fun ⟨a,e⟩ => ⟨(a,x.2),Prod.ext e rfl⟩,fun ⟨z,e⟩ => ⟨z.1,congrArg Prod.fst e⟩⟩

theorem solid_meridian (a : Angle) :
    IsEmbedding (fun d : Diamond => (d,a)) ∧
    ∀ t, (rim t,a) = wall (t,a) := by
  have c : Continuous (fun d : Diamond => (d,a)) := continuous_id.prodMk continuous_const
  exact ⟨(c.isClosedEmbedding (fun _ _ h => congrArg Prod.fst h)).isEmbedding,fun _ => rfl⟩

end Jones.Arborescent.Pillow.Geometry.Branched
