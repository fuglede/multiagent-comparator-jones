import ArborescentTopology.RibbonProjection

/-!
# Paths of embedded circles in a prescribed open region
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

variable {U V : Set X} {W : Set Y} {a b c : Angle → X}

/-- Every intermediate circle is embedded and remains in the given set. -/
def Curves (U : Set X) (a b : Angle → X) :=
  ∃ F : I → Angle → X, Continuous (Function.uncurry F) ∧ (∀ t, Function.Injective (F t)) ∧
    (∀ t z, F t z ∈ U) ∧ F 0 = a ∧ F 1 = b

theorem curves_iff : Curves U a b ↔
    ∃ (p : Continuous a) (q : Continuous b),
      JoinedIn {g : C(Angle,X) | Function.Injective g ∧ ∀ z, g z ∈ U} ⟨a,p⟩ ⟨b,q⟩ := by
  constructor
  · rintro ⟨F,h,i,j,rfl,rfl⟩
    let v := (⟨Function.uncurry F,h⟩ : C(I × Angle,X)).curry
    exact ⟨(v 0).continuous,(v 1).continuous,⟨v,rfl,rfl⟩,fun t => ⟨i t,j t⟩⟩
  rintro ⟨p,q,t⟩
  let v : C(I,C(Angle,X)) := ⟨t.somePath,t.somePath.continuous⟩
  exact ⟨fun i x => v i x,v.uncurry.continuous,fun i => (t.somePath_mem i).1,
    fun i => (t.somePath_mem i).2,funext (DFunLike.congr_fun t.somePath.source),
    funext (DFunLike.congr_fun t.somePath.target)⟩

theorem Curves.trans (p : Curves U a b) (q : Curves U b c) : Curves U a c := by
  obtain ⟨a,_,t⟩ := curves_iff.mp p
  obtain ⟨_,b,u⟩ := curves_iff.mp q
  exact curves_iff.mpr ⟨a,b,t.trans u⟩

theorem Curves.symm (p : Curves U a b) : Curves U b a := by
  obtain ⟨a,b,t⟩ := curves_iff.mp p
  exact curves_iff.mpr ⟨b,a,t.symm⟩

theorem Curves.mono (p : Curves U a b) (h : U ⊆ V) : Curves V a b := by
  obtain ⟨F,k,i,j,rfl,rfl⟩ := p
  exact ⟨F,k,i,fun t z => h (j t z),rfl,rfl⟩

theorem Curves.map {f : X → Y} (p : Curves U a b) (q : ContinuousOn f U)
    (j : InjOn f U) (t : MapsTo f U W) : Curves W (f ∘ a) (f ∘ b) := by
  obtain ⟨F,k,i,l,rfl,rfl⟩ := p
  refine ⟨fun i => f ∘ F i,q.comp_continuous k (fun _ => l _ _),
    fun v _ _ e => i v (j (l v _) (l v _) e),fun v z => t (l v z),rfl,rfl⟩

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
