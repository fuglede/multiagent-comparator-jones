import ArborescentTopology.OrbitBlocks

/-!
# Identifying the closed ten-letter word with the product torus curve
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

theorem orbit_period (n : ℕ) : orbit (n:ℝ) = orbit 0 ∘ (shift true ^ n) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero];rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_comm,orbit_step,ih,pow_succ]
    rfl

theorem Blocks.pair {n : ℕ} {u : I → ℝ} {g : I → Pin → Plane} (b : Blocks n u g) :
    Pairs (closedBraid (timed (fun t => n*(t:ℝ)))) (closedBraid g) := by
  have a := (retime (g := fun t => n*(t:ℝ)) b.cont (continuous_const.mul continuous_subtype_val)
    (by simpa using b.start) (by simpa using b.stop)).symm.close
  have k := b.guide.closed (shift true ^ n) (by rw [timed,timed,b.start,b.stop,orbit_period])
    (by rw [b.first,b.last])
  exact (a.trans k).braids

theorem five_blocks : ∃ K : Set Model,
    linkClass K = torusWord true ∧ Pairs K (Direct.torusCurve 3 5) := by
  have a := Blocks.startBlock
  have b := a.add
  have c := b.add
  have d := c.add
  have e := d.add
  have p := e.pair
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at p
  refine ⟨_,?_,p.symm.trans rotating_pair⟩
  rw [d.close_mul,c.open_mul,b.open_mul,a.open_mul,pair_class]
  simp only [torusWord,pair,Bool.not_true,mul_assoc]

theorem torus_flip : torusWord true = torusWord false := by
  let x := letter true
  let y := letter false
  change sew (x*y) (x*y*(x*y)*(x*y)*(x*y)) = sew (y*x) (y*x*(y*x)*(y*x)*(y*x))
  simp only [mul_assoc,sew_assoc]
  rw [sew_comm]
  simp only [sew_assoc,mul_assoc]

theorem word_pair {K : Set Model} {b : Bool} (k : linkClass K = oddWord b) :
    Pairs K (Direct.torusCurve 3 5) := by
  obtain ⟨L,u,v⟩ := five_blocks
  have j : torusWord b = torusWord true := by cases b;exact torus_flip.symm;rfl
  exact (Pairs.ambient (link_iff.mp
    (k.trans ((braid_reduction _).trans (j.trans u.symm))))).trans v

end Jones.Arborescent.Pillow.Geometry.Weave
