import ArborescentTopology.QuarterPaths

/-!
# Identifying the two embeddings of the complete system of arcs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

def newTrace := (Subtype.val ∘ target) '' closedBraid fullPath

def original := numerator
  (SumBall.join (tilt '' openBraid (Wing.track false)) (tilt '' openBraid (Wing.track true)))
  (tilt '' openBraid Roof.track)

theorem original_trace (w) : w ∈ (Subtype.val ∘ source) '' original ↔ Wing.swept w ∨ Roof.swept w := by
  have e : (Subtype.val ∘ source) '' original =
      (Wing.picture false ∪ Wing.picture true) ∪ Roof.picture := by
    rw [original,sides,SumBall.join,Set.image_union,Set.image_union,Set.image_union]
    simp only [Roof.picture,Wing.picture,flank,crown,Set.image_image,Function.comp_def]
  rw [e,Wing.image,Wing.image]
  constructor
  · rintro ((a|a)|a)
    · exact .inl (Wing.forward _ a)
    · exact .inl (Wing.forward _ a)
    exact .inr (Roof.backward a)
  rintro (a|a)
  · obtain ⟨i,k⟩ := Wing.backward a
    cases i
    · exact .inl (.inl k)
    exact .inl (.inr k)
  exact .inr (Roof.forward a)

theorem center_value (t : I) : (t:ℝ)-1/2 ∈ Center :=
  ⟨by linarith [t.prop.1],by linarith [t.prop.2]⟩

theorem center_onto {x} (a : x ∈ Center) : ∃ t : I, (t:ℝ)-1/2 = x :=
  ⟨⟨x+1/2,by constructor <;> linarith [a.1,a.2]⟩,add_sub_cancel_right ..⟩

theorem new_corners (w) : w ∈ newTrace ↔
    ∃ i j t k, (project i j t ((if j then bridge t else run i t) k)).see = w := by
  rw [newTrace,closed_range]
  constructor
  · rintro ⟨_,⟨t,k,rfl⟩,rfl⟩
    obtain ⟨i,u,rfl⟩ := scale_onto t
    obtain ⟨j,s,rfl⟩ := scale_onto u
    have d := full_corner i j s
    obtain ⟨l,e⟩ := Set.ext_iff.mp d (fullPath (corner i j s) k) |>.mp ⟨k,rfl⟩
    exact ⟨i,j,s,l,by rw [e];exact (target_corner ..).symm⟩
  rintro ⟨i,j,t,k,rfl⟩
  obtain ⟨l,e⟩ := Set.ext_iff.mp (full_corner i j t) ((if j then bridge t else run i t) k)
    |>.mpr ⟨k,rfl⟩
  exact ⟨_,⟨corner i j t,l,rfl⟩,by rw [e];exact target_corner ..⟩

theorem new_trace (w) : w ∈ newTrace ↔ Wing.swept w ∨ Roof.swept w := by
  rw [new_corners]
  constructor
  · rintro ⟨i,(_|_),t,(_|_|_),rfl⟩
    · exact .inr ⟨i,_,center_value t,.inr rfl⟩
    · exact .inl ⟨i,_,center_value t,.inl ⟨false,rfl⟩⟩
    · exact .inl ⟨i,_,center_value t,.inl ⟨true,rfl⟩⟩
    · exact .inr ⟨i,_,center_value t,.inl ⟨false,rfl⟩⟩
    · exact .inr ⟨i,_,center_value t,.inl ⟨true,rfl⟩⟩
    exact .inl ⟨i,_,center_value t,.inr rfl⟩
  rintro (⟨i,x,h,v⟩|⟨i,x,h,v⟩) <;> obtain ⟨t,rfl⟩ := center_onto h
  · rcases v with ⟨(_|_),rfl⟩|rfl
    · exact ⟨i,false,t,.centerPin,rfl⟩
    · exact ⟨i,false,t,.high,rfl⟩
    exact ⟨i,true,t,.high,rfl⟩
  rcases v with ⟨(_|_),rfl⟩|rfl
  · exact ⟨i,true,t,.low,rfl⟩
  · exact ⟨i,true,t,.centerPin,rfl⟩
  exact ⟨i,false,t,.low,rfl⟩

theorem swept_pair : Pairs original (closedBraid fullPath) := by
  have v : (Subtype.val ∘ source) '' original = (Subtype.val ∘ target) '' closedBraid fullPath :=
    Set.ext fun w => (original_trace w).trans (new_trace w).symm
  refine ⟨source.trans target.symm,?_⟩
  apply Set.image_injective.mpr (Subtype.val_injective.comp target.injective)
  rw [Set.image_image,← v]
  simp only [Function.comp_def,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]

end Jones.Arborescent.Pillow.Geometry.Weave
