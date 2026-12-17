import ArborescentTopology.BraidPairs

/-!
# Affine coordinates in the interior of a page
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

def weight (p : Plane) := 1 + |p.1| + |p.2|

theorem positive (p : Plane) : 0 < weight p := by
  unfold weight
  positivity

def inside (p : Plane) : Plane := (2*p.1 / weight p,p.2 / weight p)

theorem inside_cont : Continuous inside := by
  have t : Continuous weight := by unfold weight;fun_prop
  exact ((continuous_const.mul continuous_fst).div t (fun p => (positive p).ne')).prodMk
    (continuous_snd.div t (fun p => (positive p).ne'))

theorem gap (p : Plane) : 1 - SumBall.norm (inside p) = (weight p)⁻¹ := by
  unfold SumBall.norm inside
  simp only [abs_div,abs_mul,abs_of_pos (positive p),abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have t := (positive p).ne'
  field_simp
  unfold weight
  ring

theorem interior (p : Plane) : SumBall.norm (inside p) < 1 := by
  rw [← sub_pos,gap]
  exact inv_pos.mpr (positive p)

def outside (d : Plane) : Plane :=
  (d.1/2 / (1 - SumBall.norm d),d.2 / (1 - SumBall.norm d))

theorem outside_inside (p : Plane) : outside (inside p) = p := by
  rw [outside,gap,inside]
  have h := (positive p).ne'
  apply Prod.ext <;> dsimp only <;> field_simp

theorem inside_outside {d : Plane} (h : SumBall.norm d < 1) : inside (outside d) = d := by
  have k := sub_pos.mpr h
  have e : weight (outside d) = (1 - SumBall.norm d)⁻¹ := by
    rw [weight,outside]
    simp only [abs_div,abs_of_pos k,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    field_simp
    unfold SumBall.norm
    ring
  rw [inside,e,outside]
  apply Prod.ext <;> dsimp only <;> field_simp

theorem inside_inj : Function.Injective inside :=
  Function.LeftInverse.injective outside_inside

def diskPoint (p : Plane) : Diamond := ⟨inside p,(inside_iff.mp (interior p)).le⟩

theorem diskPoint_cont : Continuous diskPoint := inside_cont.subtype_mk _

variable {N X : Type}

def pattern (f : I → N → Plane) : Pattern := plot (fun t => inside ∘ f t)

theorem pattern_draw (p : I → Diamond → X) (f : I → N → Plane) :
    draw p (pattern f) = {x | ∃ t i, p t (diskPoint (f t i)) = x} := by
  ext x
  constructor
  · rintro ⟨t,d,⟨i,h⟩,rfl⟩
    exact ⟨t,i,congrArg (p t) (Subtype.ext h)⟩
  rintro ⟨t,i,rfl⟩
  exact ⟨t,_,⟨i,rfl⟩,rfl⟩

theorem deformation [Finite N] {loop : Bool} (H : I → I → N → Plane)
    (c : ∀ i, Continuous fun z : I × I => H z.1 z.2 i) (j : ∀ s t, Function.Injective (H s t))
    (v : ∀ s u, Ends loop (H s) (H u)) :
    Carries loop (pattern (H 0)) (pattern (H 1)) := by
  have h : Deformation loop (fun s t => inside ∘ H s t) := by
    refine ⟨fun s => ⟨fun i => inside_cont.comp ((c i).comp (continuous_const.prodMk continuous_id)),
      fun _ _ => interior _,fun t => inside_inj.comp (j s t)⟩,
      fun i => inside_cont.comp (c i),fun s u => ⟨?_,?_⟩⟩
    · intro l t a
      rw [(v s u).fixed l t a]
    intro l
    obtain ⟨e,b,d⟩ := (v s u).perm l
    exact ⟨e,by rw [b];rfl,by rw [d];rfl⟩
  exact h.extend 0 1

end Jones.Arborescent.Pillow.Geometry.Weave
