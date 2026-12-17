import ArborescentTopology.FixedSeam

/-!
# Injections at the annulus and two independent loops at the outer torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch Reduced
attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set Ball}
    {C : TangleCover X A} {D : TangleCover Y B}

theorem based_injection (f : C(X,Y)) (p : Injects f.continuous)
    {x : X} {y : Y} (e : y = f x) : Function.Injective (based f e) := by
  subst y
  exact p x

theorem independent_port (u : Injects C.embedding.continuous) (i : Bool) :
    Commute (around C i) (across C i) ∧ ¬ Dependent (around C i) (across C i) := by
  have t : Commute (vertical i) (horizontal i) :=
    isMulCommutative_iff.mp (torus_comm _) _ _
  refine ⟨t.map (portMap C i),fun h => ?_⟩
  obtain ⟨m,n,e,k⟩ := (dependent_iff (portMap C i) (u _)).mp h
  have g : horizontal i ^ (-n) * vertical i ^ m = 1 := by rw [k,zpow_neg,inv_mul_cancel]
  obtain ⟨a,b⟩ := torus_free i g
  omega

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

theorem annular_injections (s : LocalExtension X) (t : LocalExtension Y)
    (p : Independent (across C true) (around C true))
    (q : Independent (across D false) (around D false)) :
    Function.Injective (annLeft C D) ∧ Function.Injective (annRight C D) := by
  obtain ⟨L,_,f,g,u,v,m⟩ := amalgam _ _ p.embeds q.embeds
  have e : f (around C true) = g (around D false) := by
    have d : f (around C true ^ (1 : ℤ)) = g (around D false ^ (1 : ℤ)) :=
      m (Multiplicative.ofAdd 1)
    simpa using d
  obtain ⟨k,a,b⟩ := annular_lift s t f g e
  exact ⟨fun _ _ h => u (by rw [← a,← a,h]),fun _ _ h => v (by rw [← b,← b,h])⟩

theorem fixed_annulus (s : LocalExtension X) (t : LocalExtension Y)
    (p : Independent (across C true) (around C true))
    (q : Independent (across D false) (around D false))
    (l : FixesFactor (AtPort C true) ∨ IsMulCommutative (AtPort C true))
    (r : FixesFactor (AtPort D false) ∨ IsMulCommutative (AtPort D false)) :
    FixesFactor (AtPort (horizontal_sum C D) false) := by
  obtain ⟨i,j⟩ := annular_injections s t p q
  obtain ⟨a,b,_,g⟩ := annular_data s t C D
  obtain ⟨u,v⟩ := independent_port (C := horizontal_sum C D) (independent_sum s t p q) false
  exact FixesFactor.seam l r i j a b u v g

theorem fixed_filling (s : LocalExtension X) (t : LocalExtension Y)
    (p : Injects C.embedding.continuous) (q : Injects D.embedding.continuous)
    (l : FixesFactor (AtPort C false)) (r : FixesFactor (AtPort D true)) :
    FixesFactor (AtFilling C D) := by
  obtain ⟨i,j,_⟩ := sewn_torus (C := C) (D := D) s t p q
  obtain ⟨_,m,g⟩ := filling_data s t C D
  have n : around C false ≠ 1 := by
    intro h
    exact one_ne_zero ((injective_independent (C := C) p false).infinite 1 (by rwa [zpow_one]))
  have a : Function.Injective (fillLeft C D) := i _
  have b : Function.Injective (fillRight C D) := based_injection _ j _
  intro F inst f h
  exact FixesFactor.join (l := fillLeft C D) (r := fillRight C D) @l @r a b n m g f h

end Jones.Arborescent.Pillow.Geometry.Holonomy
