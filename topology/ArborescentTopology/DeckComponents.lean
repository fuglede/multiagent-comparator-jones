import ArborescentTopology.DeckSequence

/-!
# Permutation representations on the components of lifted pieces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℤ}
variable {c : Cochain X ℤ} {d : Cochain Y ℤ}

abbrev Regular (m : ℕ) := ZMod m → ℚ

def shift (m : ℕ) (k : ℤ) : Module.End ℚ (Regular m) where
  toFun f i := f (i + k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Indexing

variable (a : Indexing c n)

def functions : Regular n.natAbs →ₗ[ℚ] H0 (Sheet c) where
  toFun f := ⟨f ∘ a.index,fun p => (a.near p).mono fun _ e => congrArg f e⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bijective : Function.Bijective a.functions := by
  constructor
  · intro f g e
    funext i
    obtain ⟨p,rfl⟩ := a.onto i
    exact congrArg (fun u : H0 (Sheet c) => u.val p) e
  intro u
  refine ⟨u.val ∘ Function.surjInv a.onto,Subtype.ext (funext fun p => ?_)⟩
  exact on_path (local_value u) ((a.paths _ p).mpr (Function.rightInverse_surjInv a.onto _))

def equivalence : Regular n.natAbs ≃ₗ[ℚ] H0 (Sheet c) :=
  LinearEquiv.ofBijective a.functions a.bijective

theorem permutation (h : Closed c) (k : ℤ) (f : Regular n.natAbs) :
    actionZero h k (a.equivalence f) = a.equivalence (Alexander.shift _ k f) := by
  apply Subtype.ext
  funext p
  exact congrArg f (a.shift p k)

end Indexing

def homeo (e : X ≃ₜ Y) : H1 Y ≃ₗ[ℚ] H1 X where
  __ := onOne e.continuous
  invFun := onOne e.symm.continuous
  left_inv a := by
    obtain ⟨b,rfl⟩ := represent a
    refine congrArg cls (Subtype.ext (funext fun x => funext fun y => ?_))
    exact congrArg₂ b.val (e.apply_symm_apply x) (e.apply_symm_apply y)
  right_inv a := by
    obtain ⟨b,rfl⟩ := represent a
    refine congrArg cls (Subtype.ext (funext fun x => funext fun y => ?_))
    exact congrArg₂ b.val (e.symm_apply_apply x) (e.symm_apply_apply y)

theorem conjugate (h : Closed c) (k : Closed d) (e : Sheet c ≃ₜ Sheet d) (m l : ℤ)
    (t : ∀ p, e (move m p) = move l (e p)) (a : H1 (Sheet d)) :
    actionOne h m (homeo e a) = homeo e (actionOne k l a) := by
  obtain ⟨b,rfl⟩ := represent a
  refine congrArg cls (Subtype.ext (funext fun x => funext fun y => ?_))
  exact congrArg₂ b.val (t x) (t y)

theorem deck_invariant [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    (h : Closed c) (k : Closed d) (p : Generator h) (q : Generator k) (f : X ≃ₜ Y) :
    ∃ (E : H1 (Sheet d) ≃ₗ[ℚ] H1 (Sheet c)) (s : ℤ), V.UnitVal s ∧
      ∀ m a, actionOne h m (E a) = E (actionOne k (m*s) a) := by
  obtain ⟨e,_,s,u,t⟩ := unmarked h k p q f
  exact ⟨homeo e,s,u,fun m => conjugate h k e m _ (fun z => t z m)⟩

end Jones.Arborescent.Pillow.Geometry.Alexander
