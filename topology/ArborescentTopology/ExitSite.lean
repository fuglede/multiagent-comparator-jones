import ArborescentTopology.ExitPair

/-!
# A free diagonal segment on an arbitrary locally simple projected arc
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace ExitOrder

open CircuitOrder

variable {x y z : Plane} {a b r s : ℝ} {u v w : Angle}

variable {f : ℝ → Plane} {d t : ℝ} {Q : Plane → Plane} {U : Set Plane}

def diagonal (i : Unit × Bool) : Plane := (sign i.2,sign i.2)

theorem diagonal_ne (i) : diagonal i ≠ 0 := by
  rcases i with ⟨_,_|_⟩ <;> simp [diagonal,sign,Prod.ext_iff]

theorem diagonal_distinct : Function.Injective (arg ∘ diagonal) := by
  intro i j h
  have b := congrArg vector h
  rw [Function.comp_apply,Function.comp_apply,arg_eq (diagonal_ne _),arg_eq (diagonal_ne _)] at b
  rcases i with ⟨⟨⟩,_|_⟩ <;> rcases j with ⟨⟨⟩,_|_⟩ <;>
    norm_num [unitVec,diagonal,sign,SumBall.norm] at b <;> rfl

variable {F : Angle → Space}

def Simple (F : Angle → Space) (u : Angle) (d : ℝ) :=
  InjOn (fun s => (F (u + phase s)).1) (Icc (-d) d)

theorem between (q : 0 < t) (h : t ≤ d) (b : Bool) :
    sign b * t ∈ Icc (-d) d ∧ sign b * t ≠ 0 := by
  cases b <;> simp [sign,q.ne'] <;> constructor <;> linarith

theorem simple_star (c : Continuous F) (p : Simple F u d) (k : 0 < d) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ T B,
      Star (F u).1 (along F (fun _ : Unit => u)) diagonal d r T B := by
  let m (_ : Unit) := u
  have b (i : Unit × Bool) : along F m i d ≠ (F u).1 := by
    obtain ⟨a,h⟩ := between k le_rfl i.2
    have j : (0:ℝ) ∈ Icc (-d) d := ⟨by linarith,k.le⟩
    exact fun e => h (p a j (by simpa [show phase 0 = 0 from rfl,along,point,m] using e))
  have g : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, ∃ t v, Last (F u).1 (along F m i) d r t v :=
    eventually_all.mpr fun i => last_exit (along_cont c m i) k (by rw [along,point_zero]) (b i)
  filter_upwards [g,self_mem_nhdsWithin] with r j l
  choose T V h using j
  have a : Function.Injective V := by
    intro i o e
    have z (i) := between (h i).inside.1 (h i).inside.2.le i.2
    have w := p (z i).1 (z o).1 (by
      change along F m i _ = along F m o _
      rw [(h i).endpt,(h o).endpt,e])
    have q := (h i).inside.1
    have s := (h o).inside.1
    rcases i with ⟨⟨⟩,_|_⟩ <;> rcases o with ⟨⟨⟩,_|_⟩ <;>
      first | rfl | simp [sign] at w;linarith
  obtain ⟨W,f,z,y,v⟩ := double_sweep diagonal_distinct a
  have w : Exits (F u).1 (along F m) (arg ∘ diagonal) d r T W :=
    ⟨l,fun i => by rw [y];exact h i,f,z,v⟩
  exact ⟨_,_,w.star diagonal_ne⟩

theorem free_simple {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}
    (p : Flatten.Marked F m s) (h : u ∉ range m) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Simple F u d := by
  have t : Continuous (fun x : ℝ => u + phase x) := continuous_const.add phase_quotient.continuous
  have v := t.tendsto 0
  rw [show phase 0 = 0 from rfl,add_zero] at v
  obtain ⟨l,k,b⟩ := Metric.eventually_nhds_iff.mp
    (v.eventually ((finite_range m).isClosed.isOpen_compl.eventually_mem h))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min k one_pos))]
    with d q
  obtain ⟨a,y⟩ := lt_min_iff.mp q
  have g : Icc (-d) d ⊆ Ioc (-1:ℝ) (-1+2) :=
    Icc_subset_Ioc (by linarith) (by linarith)
  intro x i z j e
  have m' : u + phase x ∉ range m :=
    b (y:=x) (by rw [Real.dist_0_eq_abs]; exact (abs_le.mpr i).trans_lt a)
  rcases p.fibers _ _ e with w|⟨o,⟨w,_⟩|⟨w,_⟩⟩
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (g i) (g j)).mp (add_left_cancel w)
  · exact (m' ⟨_,w.symm⟩).elim
  exact (m' ⟨_,w.symm⟩).elim

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
