import ArborescentTopology.TrailCircuit

/-!
# Give the crossing visits and the base arc constant local heights
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

open Bend Flatten

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {o : Fin n → Bool}

variable {q : Angle}

open Sampling Sampling.Cabling Sampling.Cabling.Collar

def limit (x : ℝ) := min 1 (max (-1) (2*x))

theorem limit_cont : Continuous limit := by unfold limit;fun_prop

theorem limit_near (b) : ∀ᶠ x in 𝓝 (sign b), limit x = sign b := by
  cases b
  · have e : sign false = -1 := rfl
    rw [e]
    filter_upwards [eventually_lt_nhds (show (-1:ℝ) < -1/2 by norm_num)] with x k
    rw [limit,max_eq_left (by linarith),min_eq_right (by norm_num)]
  have e : sign true = 1 := rfl
  rw [e]
  filter_upwards [eventually_gt_nhds (show (1:ℝ)/2 < 1 by norm_num)] with x k
  rw [limit,max_eq_right (by linarith),min_eq_left (by linarith)]

theorem constant_heights (p : Based F m o q) :
    ∃ h : Angle → ℝ, Continuous h ∧ Bend.Ordered m o h ∧
      ∀ z ∈ anchors m q, ∀ᶠ y in 𝓝 z, h y = h z := by
  let j : Option (Visit n) → Angle := fun i => i.elim q m
  let c : Option (Visit n) → Bool := fun i => i.elim true (upper o)
  have a : Function.Injective j := by
    rintro (_|i) (_|k) e
    · rfl
    · exact (p.free ⟨_,e.symm⟩).elim
    · exact (p.free ⟨_,e⟩).elim
    exact congrArg some (p.distinct e)
  obtain ⟨h,t,_,g⟩ := signs a c
  have v (i) : ∀ᶠ y in 𝓝 (j i), limit (h y) = sign (c i) := by
    have d := t.tendsto (j i)
    rw [g] at d
    exact d.eventually (limit_near _)
  refine ⟨limit ∘ h,limit_cont.comp t,fun i => ?_,fun z b => ?_⟩
  · have l : (limit ∘ h) (m i) = sign (upper o i) := (v (some i)).self_of_nhds
    rw [l]
    cases upper o i <;> norm_num [sign]
  have r : z ∈ range j := by
    rcases b with rfl|⟨i,rfl⟩
    · exact ⟨none,rfl⟩
    exact ⟨some i,rfl⟩
  obtain ⟨i,rfl⟩ := r
  exact (v i).mono fun _ e => e.trans (v i).self_of_nhds.symm

structure Levelled (F : Angle → Space) (m : Visit n → Angle) (o : Fin n → Bool)
    (q : Angle) : Prop extends Based F m o q where
  speed : Moving (front F)
  flat : ∀ z ∈ anchors m q, ∀ᶠ y in 𝓝 z, (F y).2 = (F z).2

theorem levelled (p : Charted F m o) :
    ∃ G q, Levelled G m o q ∧ Ambient (knot F) (knot G) := by
  obtain ⟨H,z,b,j⟩ := based p
  obtain ⟨G,f,l,u⟩ := circuit b
  obtain ⟨h,c,t,g⟩ := constant_heights f
  have m' := ordered_marked f.toMarked c t
  exact ⟨liftAt G h,z,⟨⟨m',f.free,f.base,f.axes⟩,u,g⟩,
    j.trans (l.trans (Bend.height f.toMarked m' (fun _ => rfl)))⟩

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
