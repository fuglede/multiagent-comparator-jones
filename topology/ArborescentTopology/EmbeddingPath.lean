import ArborescentTopology.PoleAmbient

/-!
# Concatenating paths of embedded pairs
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

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {A B C : Source → X}

def Deforms (A B : Source → X) :=
  ∃ F : I → Source → X, Embedded F ∧ F 0 = A ∧ F 1 = B

theorem deforms_iff : Deforms A B ↔
    ∃ (p : Continuous A) (q : Continuous B),
      JoinedIn {g : C(Source,X) | Function.Injective g} ⟨A,p⟩ ⟨B,q⟩ := by
  constructor
  · rintro ⟨F,h,rfl,rfl⟩
    let v := (⟨Function.uncurry F,h.1⟩ : C(I × Source,X)).curry
    exact ⟨(v 0).continuous,(v 1).continuous,⟨v,rfl,rfl⟩,h.2⟩
  rintro ⟨p,q,t⟩
  let v : C(I,C(Source,X)) := ⟨t.somePath,t.somePath.continuous⟩
  exact ⟨fun i x => v i x,⟨v.uncurry.continuous,t.somePath_mem⟩,
    funext (DFunLike.congr_fun t.somePath.source),funext (DFunLike.congr_fun t.somePath.target)⟩

theorem Deforms.trans (p : Deforms A B) (q : Deforms B C) : Deforms A C := by
  obtain ⟨a,_,t⟩ := deforms_iff.mp p
  obtain ⟨_,b,u⟩ := deforms_iff.mp q
  exact deforms_iff.mpr ⟨a,b,t.trans u⟩

theorem Deforms.symm (p : Deforms A B) : Deforms B A := by
  obtain ⟨a,b,t⟩ := deforms_iff.mp p
  exact deforms_iff.mpr ⟨b,a,t.symm⟩

theorem Deforms.refl (p : Continuous A) (q : Function.Injective A) : Deforms A A :=
  deforms_iff.mpr ⟨p,p,.refl q⟩

theorem Deforms.pre (h : Deforms A B) {g : Source → Source} (p : Continuous g)
    (q : Function.Injective g) : Deforms (A ∘ g) (B ∘ g) := by
  obtain ⟨F,t,rfl,rfl⟩ := h
  exact ⟨fun i => F i ∘ g,⟨t.1.comp (continuous_fst.prodMk (p.comp continuous_snd)),
    fun i => (t.2 i).comp q⟩,rfl,rfl⟩

theorem Deforms.post {Z : Type} [MetricSpace Z] (h : Deforms A B) {g : X → Z}
    (p : Continuous g) (q : Function.Injective g) : Deforms (g ∘ A) (g ∘ B) := by
  obtain ⟨F,t,rfl,rfl⟩ := h
  exact ⟨fun i => g ∘ F i,⟨p.comp t.1,fun i => q.comp (t.2 i)⟩,rfl,rfl⟩

theorem Deforms.drawn {L : Source → Space} {D : Plan α} {E : Plan β}
    [Fintype α] [Fintype β] (t : Deforms G L) (p : Drawn G D) (q : Drawn L E) :
    Joined D.pair E.pair := by
  obtain ⟨_,g,rfl,rfl⟩ := t
  exact g.drawn p q

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
