import ArborescentTopology.CableRadius

/-!
# Realizing a continuous winding-one loop by a nearby embedded companion
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

variable {U : Set Normal} {e : Angle ≃ₜ Angle} {f : Normal → Normal}

open Winding

variable {F G : Angle → ℝ} {a : ℝ}

def liftGood (U : Set Normal) (f : Normal → Normal) :=
  {z ∈ U | 0 < (f z).2.1}

theorem liftGood_open (h : IsOpen U) (t : ContinuousOn f U) : IsOpen (liftGood U f) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z g
  have v := (t.continuousAt (h.mem_nhds g.1)).snd.fst
  exact inter_mem (h.mem_nhds g.1) (v (lt_mem_nhds g.2))

theorem thread_small (h : IsOpen U) (g : Contains U r) (k : 0 < r)
    (t : ContinuousOn f U) (p : Continuous F) (q : Continuous G)
    (w : ∀ z, 0 < (f (shell r (traceLoop F G z))).2.1) :
    Reaches U r f := by
  let L (z : (I × Angle) × ℝ) := thread r F G z.2 z.1.1 z.1.2
  let M (z : (I × Angle) × ℝ) := thread r F G z.2 1 z.1.2
  have l : Continuous L := thread_cont r p q
  have m : Continuous M := l.comp ((continuous_const.prodMk continuous_fst.snd).prodMk continuous_snd)
  let A (z : (I × Angle) × ℝ) := r + z.2*amount F z.1.1 z.1.2
  have c : Continuous A := by unfold A amount;fun_prop
  have j := isOpen_lt (continuous_const (y:=0)) c
  have o := ((j.inter (h.preimage l)).inter ((liftGood_open h t).preimage m))
  obtain ⟨a,u,d⟩ := tube o (fun z => by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa [A] using k
    · change thread r F G 0 z.1 z.2 ∈ U
      rw [thread,zero_mul,add_zero]
      exact g _ ⟨k.le,le_rfl⟩ _
    change thread r F G 0 1 z.2 ∈ liftGood U f
    rw [thread_end]
    exact ⟨g _ ⟨k.le,le_rfl⟩ _,w _⟩)
  have v (i z) := d (i,z) a ⟨by linarith,le_rfl⟩
  exact ⟨_,⟨thread r F G a,l.comp (continuous_id.prodMk continuous_const),
    fun i => thread_inj u.ne' i (fun z => (v i z).1.1),
    fun i z => ⟨(v i z).1.2,shell_off (v i z).1.1 _⟩,thread_begin ..,rfl⟩,
    fun z => (v 1 z).2.2⟩

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
