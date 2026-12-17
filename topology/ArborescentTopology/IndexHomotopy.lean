import ArborescentTopology.WindingVector

/-!
# Constancy of the winding vector under homotopy
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {ι : Type}

variable {α : Type}

variable (T : Ties A α) {f g : Boundary → Angle}

theorem Ties.constant (z : Angle) : T.index (fun _ => z) = 0 := by
  obtain ⟨x,rfl⟩ := phase_quotient.surjective z
  exact T.lifted (u := fun _ => x) continuousOn_const

theorem Ties.homotopy (a : ContinuousOn f A) (b : ContinuousOn g A)
    {H : I × I → Angle} (c : Continuous H)
    (l : ∀ t, H (0,t) = f (T.run t)) (r : ∀ t, H (1,t) = g (T.run t))
    (e : ∀ s i, H (s,T.l i) = H (s,T.r i)) : T.index g = T.index f := by
  obtain ⟨u,v,w,d⟩ := T.witness a
  let F : C(I × I,Angle) := ⟨H,c⟩
  let U : C(I,ℝ) := ⟨u,v⟩
  have h (t) : F (0,t) = phase (U t) := (l t).trans (w t).symm
  let L := circle_cover.liftHomotopy F U h
  have j (s t) : phase (L (s,t)) = H (s,t) := congrFun (circle_cover.liftHomotopy_lifts F U h) (s,t)
  have m (t) : L (0,t) = u t := circle_cover.liftHomotopy_zero F U h t
  refine T.computation b (L.continuous.comp (continuous_const.prodMk continuous_id))
    (fun t => (j 1 t).trans (r t)) ?_
  intro i
  have q : (fun s => L (s,T.l i)) = fun s => L (s,T.r i) + 2*T.index f i := by
    refine circle_cover.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      ((L.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const)
      (funext fun s => ?_) 0 (by rw [m,m,d])
    exact ((j _ _).trans ((e s i).trans (j _ _).symm)).trans
      (phase_iff.mpr ⟨T.index f i,rfl⟩).symm
  exact congrFun q 1

theorem coords_on (a : q ∉ A) : ContinuousOn (coords q) A := fun z m =>
  (coords_cont (x := z) (q := q) (fun e => a (e ▸ m))).continuousWithinAt

theorem wind_on (a : q ∉ A) (b : p ∉ A) (d : p ≠ q) : ContinuousOn (wind q p) A :=
  fun x m => (wind_cont (x := x) d (fun e => a (e ▸ m)) (fun e => b (e ▸ m))).continuousWithinAt

theorem Ties.slide (a : q ∉ A) {y : Boundary} (b : JoinedIn (Aᶜ ∩ {q}ᶜ) x y) :
    T.index (wind q y) = T.index (wind q x) := by
  let γ := b.somePath
  have d : Continuous (coords q ∘ γ) := continuous_iff_continuousAt.mpr fun t =>
    (coords_cont (b.somePath_mem t).2).comp γ.continuous.continuousAt
  let H (z : I × I) := coords q (T.run z.2) - coords q (γ z.1)
  have c : Continuous H := (((coords_on a).comp_continuous T.cont T.inside).comp continuous_snd).sub
    (d.comp continuous_fst)
  have h (z) : H z ≠ 0 := by
    have r := b.somePath_mem z.1
    have u : T.run z.2 ≠ q := fun e => a (e ▸ T.inside _)
    intro l
    have m := (point_coords u).symm.trans
      ((congrArg (point q) (sub_eq_zero.mp l)).trans (point_coords r.2))
    exact r.1 (m ▸ T.inside _)
  have w : Continuous (arg ∘ H) :=
    continuous_iff_continuousAt.mpr fun z => (arg_cont (h z)).comp c.continuousAt
  exact T.homotopy (wind_on a b.source_mem.1 b.source_mem.2)
    (wind_on a b.target_mem.1 b.target_mem.2) w
    (fun t => by simp [H,wind]) (fun t => by simp [H,wind]) (fun s i => by simp [H,T.cross])

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
