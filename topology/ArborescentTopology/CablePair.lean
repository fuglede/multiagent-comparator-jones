import ArborescentTopology.CableCurve

/-!
# Holding one companion fixed and reversing the other traversal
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

def linkMap (a b : Angle → X) (x : Source) := if x.1 then b (-x.2) else a x.2

variable {a b c : Angle → X}

theorem linkMap_cont (p : Continuous a) (q : Continuous b) : Continuous (linkMap a b) := by
  apply continuous_prod_of_discrete_left.mpr
  rintro (_|_)
  · exact p
  exact q.comp continuous_neg

omit [TopologicalSpace X] in
theorem linkMap_inj (p : Function.Injective a) (q : Function.Injective b)
    (h : ∀ z, b z ∉ range a) : Function.Injective (linkMap a b) := by
  rintro ⟨_|_,x⟩ ⟨_|_,y⟩ e
  · exact Prod.ext rfl (p e)
  · exact (h (-y) ⟨x,e⟩).elim
  · exact (h (-x) ⟨y,e.symm⟩).elim
  exact Prod.ext rfl (neg_injective (q e))

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem linkMap_comp (f : X → Y) (a b : Angle → X) :
    f ∘ linkMap a b = linkMap (f ∘ a) (f ∘ b) := by
  funext x
  simp only [linkMap,Function.comp_apply]
  split <;> rfl

theorem linkMap_joint {F : I → Angle → X} (p : Continuous a)
    (q : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry fun i => linkMap a (F i)) := by
  let f (z : Bool × I × Angle) := linkMap a (F z.2.1) (z.1,z.2.2)
  have w : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    rintro (_|_)
    · exact p.comp continuous_snd
    exact q.comp (continuous_fst.prodMk continuous_snd.neg)
  exact w.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))

variable {Z : Type} [MetricSpace Z] {k u v : Angle → Z}

theorem Curves.pair (p : Curves (range k)ᶜ u v) (q : Continuous k)
    (j : Function.Injective k) : Deforms (linkMap k u) (linkMap k v) := by
  obtain ⟨F,t,i,l,rfl,rfl⟩ := p
  exact ⟨fun z => linkMap k (F z),⟨linkMap_joint q t,fun z => linkMap_inj j (i z) (l z)⟩,rfl,rfl⟩

def opposite (e : Angle ≃ₜ Angle) :=
  ((Homeomorph.neg Angle).trans e).trans (Homeomorph.neg Angle)

def simultaneous (e : Angle ≃ₜ Angle) :=
  byCircle (Equiv.refl Bool) (fun b => if b then opposite e else e)

omit [TopologicalSpace X] in
theorem linkMap_parameter (a b : Angle → X) (e : Angle ≃ₜ Angle) :
    linkMap (a ∘ e) (b ∘ e) = linkMap a b ∘ simultaneous e := by
  funext x
  rcases x with ⟨_|_,z⟩
  · rfl
  change b (e (-z)) = b (- -e (-z))
  rw [neg_neg]

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
