import ArborescentTopology.MeshTies

/-!
# Realizing an arbitrary subdivision in any neighborhood of the repeated vertices
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {M N : ℕ} [NeZero M] [NeZero N] {P : Index M → Space} {Q : Index N → Space}
    {f : Index N → Index M} {i j : Index N} {k l : Index M}

variable {h : Blocks f} {s : Axis}

def spread (f : Index N → Index M) (P : Index M → Space) (r : ℝ) (i : Index N) : Space :=
  let v := r * (i.2.val : ℝ)
  let c := (P (f i)).1.1
  ((if c < (P (succ (f i))).1.1 then c+v else c-v,(P (f i)).1.2),(P (f i)).2)

omit [NeZero M] [NeZero N] in
theorem spread_zero (f : Index N → Index M) (P) : spread f P 0 = P ∘ f := by
  funext i
  simp [spread]

omit [NeZero M] [NeZero N] in
theorem spread_continuous (f : Index N → Index M) (P) : Continuous (spread f P) := by
  apply continuous_pi
  intro i
  unfold spread
  dsimp only
  split <;> fun_prop

omit [NeZero M] [NeZero N] in
theorem spread_order {r : ℝ} (t : 0 < r) (P : Index M → Space) (e : f i = f j)
    (b : i.2.val < j.2.val) :
    (spread f P r i).1.1 ≠ (spread f P r j).1.1 ∧
    ((spread f P r i).1.1 < (spread f P r j).1.1 ↔ (P (f i)).1.1 < (P (succ (f i))).1.1) := by
  have a : r * (i.2.val : ℝ) < r * j.2.val := mul_lt_mul_of_pos_left (by exact_mod_cast b) t
  simp only [spread,e]
  split
  · exact ⟨ne_of_lt (by linarith),iff_of_true (by linarith) (by assumption)⟩
  exact ⟨ne_of_gt (by linarith),iff_of_false (by linarith) (by assumption)⟩

omit [NeZero M] in
theorem Blocks.refine (h : Blocks f) (p : Generic P) {U : Set (Index N → Space)}
    (u : U ∈ 𝓝 (P ∘ f)) : ∃ Q ∈ U, Refines h P Q := by
  have a : {Q | Finer (P ∘ f) Q} ∈ 𝓝 (P ∘ f) := finer_near _
  obtain ⟨V,l,v,w⟩ := mem_nhds_iff.mp (inter_mem u a)
  have t : Tendsto (spread f P) (𝓝[>] 0) (𝓝 (P ∘ f)) :=
    (spread_zero f P) ▸ (spread_continuous f P).continuousWithinAt
  obtain ⟨r,g,m⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (t.eventually (v.eventually_mem w))).exists
  obtain ⟨R,b,y,z⟩ := regularize _ (v.mem_nhds m)
  refine ⟨R,(l b).1,p,y,(l b).2,fun i j e k => ?_⟩
  have d := spread_order g P e k
  exact (z.strict (s:=.x) (i:=i) (j:=j) d.1).trans d.2

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
