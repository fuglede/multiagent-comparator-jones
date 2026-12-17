import ArborescentTopology.StaticRestriction

/-!
# An annulus of winding one detects and extends every period
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Patch

attribute [local instance] Branched.two_pos

theorem tube_period {c : Cochain Tube ℚ} (h : Closed c) : ∃ a : ℚ, Circ c a := by
  obtain ⟨F,u⟩ := copy_exact interval_shrinks
    (h.pullback (IsOpenQuotientMap.id.prodMap phase_quotient).continuous)
  let v (z : I × ℝ) := (z.1,z.2+2)
  have m (z) : unroll I (v z) = unroll I z :=
    Prod.ext rfl (phase_iff.mpr ⟨1,by simp⟩)
  let d : I × ℝ := (0,0)
  let a := F (v d) - F d
  refine ⟨a,F,u,?_⟩
  intro x t k
  have e := integer_period (fun n => F (x,t+2*n)) a
    (fun n => by
      rw [← sub_eq_iff_eq_add',show t+2*↑(n+1) = t+2*n+2 by push_cast;ring]
      exact displacement u v (by unfold v;fun_prop) m (x,t+2*n) d) k
  simpa using e

variable {X : Type} [TopologicalSpace X] {i : Torus → X} {v : V}

theorem belt_bijective (p : Profile i v) (k : Continuous i) (j : V.UnitVal v.q) (b : Bool) :
    Function.Bijective (onOne (k.comp (belt_embedding b).continuous)) := by
  constructor
  · intro a d e
    obtain ⟨r,rfl⟩ := represent a
    obtain ⟨s,rfl⟩ := represent d
    obtain ⟨x,l,_⟩ := p.restrict (is_cycle r)
    obtain ⟨y,t,_⟩ := p.restrict (is_cycle s)
    have w := (cls_eq (restrictCycles (k.comp (belt_embedding b).continuous) r)
      (restrictCycles (k.comp (belt_embedding b).continuous) s)).mp e
    have q := ((Row.belt_period l b).exact_iff (Row.belt_period t b)).mp w
    apply (cls_eq _ _).mpr
    apply (p.exact_iff k (is_cycle r) (is_cycle s) l t).mpr
    rcases j with u|u <;> simpa [u] using q
  intro a
  obtain ⟨r,rfl⟩ := represent a
  obtain ⟨x,u⟩ := tube_period (is_cycle r)
  obtain ⟨c,h,t⟩ := p.extend (v.q • x)
  refine ⟨cls ⟨c,h⟩,(pull_class _ _ _).mpr (((Row.belt_period t b).exact_iff u).mpr ?_)⟩
  rcases j with j|j <;> simp [j]

theorem static (p : Profile i v) (k : Continuous i) (j : V.UnitVal v.q) (b : Bool)
    {c : Cochain X ℤ} {d : Cochain Tube ℤ} (h : Closed c) (u : Traces i v c 0)
    (a : IsClosedEmbedding (i ∘ belt b)) (e : d = pull c (i ∘ belt b)) :
    Function.Surjective (onZero (include_closed a e).continuous) ∧
    Function.Bijective (onOne (include_closed a e).continuous) := by
  obtain ⟨w,t,r⟩ := p.restrict h
  have m := r (t.unique u p.primitive)
  exact ⟨include_zero a e m,include_one a e m (belt_bijective p k j b)⟩

end Jones.Arborescent.Pillow.Geometry.Alexander
