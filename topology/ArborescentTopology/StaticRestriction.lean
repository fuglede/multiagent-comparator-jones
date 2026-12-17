import ArborescentTopology.StaticSheet

/-!
# Restriction to the lifted seam on a side with zero winding
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {c : Cochain X ℤ} {d : Cochain Y ℤ} {f : X → Y}

theorem include_zero [ConnectedSpace X] (j : IsClosedEmbedding f)
    (e : c = pull d f) (t : Exact d) :
    Function.Surjective (onZero (include_closed j e).continuous) := by
  subst c
  obtain ⟨F,u⟩ := t
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  intro v
  let L : ℤ → ℚ := fun m => v.val (layer (pull d f) (F ∘ f) m x)
  have a : (L ∘ level (c := d) F) ∈ constants (Sheet d) :=
    fun p => (level_constant u p).mono fun _ e => congrArg L e
  refine ⟨⟨_,a⟩,Subtype.ext (funext fun p => ?_)⟩
  let m := level (F ∘ f) p
  let g := layer (pull d f) (F ∘ f) m
  have b : Continuous g := layer_continuous (u.pullback j.continuous) m
  have k : ∀ x, ∀ᶠ y in 𝓝 x, (v.val ∘ g) y = (v.val ∘ g) x :=
    fun x => b.continuousAt.eventually (local_value v (g x))
  exact (constant_of_local k x p.base).trans (congrArg v.val (layer_level (F ∘ f) p))

theorem include_one (j : IsClosedEmbedding f) (e : c = pull d f)
    (t : Exact d) (a : Function.Bijective (onOne j.continuous)) :
    Function.Bijective (onOne (include_closed j e).continuous) := by
  subst c
  obtain ⟨F,u⟩ := t
  let k := u.pullback j.continuous
  let g := (include_closed (d := d) j rfl).continuous
  have w (m : ℤ) (b : H1 (Sheet d)) :
      onOne (layer_continuous k m) (onOne g b) =
      onOne j.continuous (onOne (layer_continuous u m) b) := by
    obtain ⟨r,rfl⟩ := represent b
    rfl
  constructor
  · intro l r e
    apply (components_dual u).1
    funext m
    apply a.1
    rw [← w,← w,e]
  intro b
  choose v s using fun m => a.2 (onOne (layer_continuous k m) b)
  obtain ⟨l,r⟩ := (components_dual u).2 v
  refine ⟨l,(components_dual k).1 (funext fun m => ?_)⟩
  exact (w m l).trans ((congrArg (onOne j.continuous) (congrFun r m)).trans (s m))

end Jones.Arborescent.Pillow.Geometry.Alexander
