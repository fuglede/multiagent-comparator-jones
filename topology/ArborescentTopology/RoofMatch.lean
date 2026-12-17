import ArborescentTopology.RoofRays

/-!
# The three portions exhaust exactly the double twist
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Roof

def picture := (Subtype.val ∘ source ∘ crown) '' (tilt '' openBraid track)

variable {v : Vertex} {q : ℝ} {k : Bool}

theorem Reads.image (h : Reads v q k) {s : I} (e : 2*(s:ℝ)-1 = q) :
    (source (crown (bar s (track s k)))).val = v.see := by
  rw [track,e,← h.pin]
  exact Box.source_ray h.valid h.pos (by rw [h.time];linarith)

theorem Reads.mem (h : Reads v q k) : v.see ∈ picture := by
  let s : I := ⟨(1+q)/2,by constructor <;> linarith [(abs_le.mp h.bound).1,(abs_le.mp h.bound).2]⟩
  rw [picture,open_range]
  exact ⟨_,⟨_,⟨s,k,rfl⟩,rfl⟩,h.image (s := s) (by dsimp only [s];ring)⟩

theorem signed (i) (q : ℝ) : sign i * (sign i * q) = q := by cases i <;> simp [sign]

theorem signed_mem {q : ℝ} (a : q ∈ Center) (i) : sign i*q ∈ Center :=
  abs_le.mp (by rw [abs_mul,Wing.signs,one_mul];exact abs_le.mpr a)

theorem forward {w} (h : swept w) : w ∈ picture := by
  obtain ⟨i,x,a,⟨j,rfl⟩|rfl⟩ := h
  · obtain ⟨u,b⟩ := label (sign i*sign j) (by rw [abs_mul,Wing.signs,Wing.signs,one_mul])
    have m := reads_active i j (signed_mem a j) b
    rw [signed] at m
    exact m.mem
  obtain ⟨u,b⟩ := label (-sign i) (by rw [abs_neg,Wing.signs])
  have m := reads_inner i (signed_mem a i) b
  rw [signed] at m
  exact m.mem

theorem inner_onto (a : |q| ≤ 1/3) : ∃ x ∈ Center, withinTime x = q := by
  have v : (-(1/2):ℝ) ≤ 1/2 := by norm_num
  have t : Continuous withinTime := by
    unfold withinTime
    exact continuous_id.div (continuous_const.add continuous_id.abs) (fun x =>
      (show 0 < 1+|x| by positivity).ne')
  apply intermediate_value_Icc v t.continuousOn
  obtain ⟨l,r⟩ := abs_le.mp a
  norm_num [withinTime]
  constructor <;> linarith

theorem time_onto (l : 1/3 ≤ q) (u : q ≤ 1) : ∃ x ∈ Center, time x = q := by
  have v : (-(1/2):ℝ) ≤ 1/2 := by norm_num
  have c : Continuous size := by unfold size;fun_prop
  have t : ContinuousOn time Center :=
    (continuous_const.sub continuous_id.abs).continuousOn.div c.continuousOn
      fun _ h => (size_pos h).ne'
  apply intermediate_value_Icc' v t
  norm_num [time,size]
  constructor <;> linarith

theorem cover (k) (a : |q| ≤ 1) : ∃ v, Reads v q k ∧ swept v.see := by
  rcases le_total |q| (1/3) with e|e
  · obtain ⟨x,b,rfl⟩ := inner_onto e
    obtain ⟨i,h⟩ := label (-sign k) (by rw [abs_neg,Wing.signs])
    exact ⟨_,reads_inner i b (by rw [h,neg_neg]),i,_,signed_mem b i,.inr rfl⟩
  obtain ⟨x,b,u⟩ := time_onto e a
  obtain ⟨i,h⟩ := Screen.signed_abs q
  obtain ⟨j,g⟩ := label (sign i * sign k) (by rw [abs_mul,Wing.signs,Wing.signs,one_mul])
  have r : sign k = sign i * sign j := by rw [g,signed]
  have v := reads_active i j b r
  rw [u,h] at v
  exact ⟨_,v,i,_,signed_mem b j,.inl ⟨j,rfl⟩⟩

theorem backward {w} (h : w ∈ picture) : swept w := by
  rw [picture,open_range] at h
  obtain ⟨_,⟨_,⟨t,k,rfl⟩,rfl⟩,rfl⟩ := h
  obtain ⟨v,p,r⟩ := cover k (q := 2*(t:ℝ)-1)
    (abs_le.mpr ⟨by linarith [t.prop.1],by linarith [t.prop.2]⟩)
  change swept (source (crown (bar t (track t k)))).val
  rwa [p.image rfl]

end Roof

end Jones.Arborescent.Pillow.Geometry.Weave
