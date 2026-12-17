import ArborescentTopology.SphereBand

/-!
# Matching branched doubles throughout a neighborhood of a two-point cutting sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Direct Graph
open ProductSphere (Surface first second on_edge pack equal invol project)
attribute [local irreducible] Ball.pt hem

variable {A B : Set Ball} {K L : Set RoundThree}

variable {d : I} {W : Type} [TopologicalSpace W] {r : W → RoundThree} {τ : W → W}

def thick (d : I) := {w : Surface | (d:ℝ) ≤ girth (surfaceMap w)}

instance thick_compact (d : I) : CompactSpace (thick d) :=
  isCompact_iff_compactSpace.mp (isClosed_le continuous_const
    (girth_continuous.comp surface_cover.quotient.continuous)).isCompact

def onThick (w : thick d) : thick d :=
  ⟨invol w.val,by change (d:ℝ) ≤ girth (surfaceMap (invol _));rw [surface_cover.over];exact w.prop⟩

structure Bridge (r : W → RoundThree) (τ : W → W) (d : I) where
  bound : d < 1
  put : thick d → W
  embed : IsEmbedding put
  over : ∀ z, r (put z) = surfaceMap z.val
  swap : ∀ z, put (onThick z) = τ (put z)

theorem agree_near (a : StandardNear A poles) (b : StandardNear B poles) :
    ∃ c : I, c < 1 ∧ ∀ z : RoundThree, (c:ℝ) < girth z →
      (z ∈ halves rays rays ↔ z ∈ halves A B) := by
  obtain ⟨s,u,f⟩ := a
  obtain ⟨t,v,g⟩ := b
  refine ⟨max s t,max_lt u v,?_⟩
  intro z l
  have H (i : Bool) (x : Ball) (e : hemi i x = z) :
      (x ∈ rays ↔ x ∈ A) ∧ (x ∈ rays ↔ x ∈ B) := by
    obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
    rw [← e,girth_hemi,level_pt] at l
    have m : max s t < r := l
    obtain ⟨o,j⟩ := max_lt_iff.mp m
    rw [rays_pt (lt_of_le_of_lt (show (0:I) ≤ s from s.prop.1) o).ne',f r o,g r j]
    exact ⟨Iff.rfl,Iff.rfl⟩
  constructor
  · rintro (⟨x,h,e⟩|⟨x,h,e⟩)
    · exact .inl ⟨x,(H false x e).1.mp h,e⟩
    exact .inr ⟨x,(H true x e).2.mp h,e⟩
  rintro (⟨x,h,e⟩|⟨x,h,e⟩)
  · exact .inl ⟨x,(H false x e).1.mpr h,e⟩
  exact .inr ⟨x,(H true x e).2.mpr h,e⟩

theorem bridge [CompactSpace W] [T2Space W] (a : StandardNear A poles) (b : StandardNear B poles)
    (k : BranchMap r τ (halves A B)) (j : Standard τ) : ∃ d, Nonempty (Bridge r τ d) := by
  obtain ⟨c,l,f⟩ := agree_near a b
  obtain ⟨d,m,t⟩ := exists_between l
  let U := {z : RoundThree | (c:ℝ) < girth z}
  have o : IsOpen U := isOpen_lt continuous_const girth_continuous
  have u (z : thick d) : surfaceMap z.val ∈ U := lt_of_lt_of_le (show (c:ℝ) < d from m) z.prop
  have v (z : Zone) : ringSlice d z ∈ U :=
    lt_of_lt_of_le (show (c:ℝ) < d from m) ((slice_range t _).mp ⟨z,rfl⟩)
  have e : 0 < d := lt_of_le_of_lt (show (0:I) ≤ c from c.prop.1) m
  obtain ⟨p,h,q,w⟩ := lift_slice (colors surface_cover) (colors k) ProductSphere.standard j o f
    IsEmbedding.subtypeVal u (δ := onThick) (fun _ => rfl) (ringSlice_embedding e t) v
    (fun z => (slice_range t _).mpr z.prop) zone_exact
  exact ⟨d,⟨⟨t,p,h,q,w⟩⟩⟩

end Jones.Arborescent.Pillow.Geometry.Comparison
