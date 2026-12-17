import ArborescentTopology.MayerVietoris

/-!
# The exact sequence of lifted pieces commutes with the deck transformations
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def actionZero {c : Cochain X ℤ} (h : Closed c) (m : ℤ) : Module.End ℚ (H0 (Sheet c)) :=
  onZero (move_continuous h m)

def actionOne {c : Cochain X ℤ} (h : Closed c) (m : ℤ) : Module.End ℚ (H1 (Sheet c)) :=
  onOne (move_continuous h m)

theorem action_zero {c : Cochain X ℤ} (h : Closed c) (a : H1 (Sheet c)) : actionOne h 0 a = a := by
  obtain ⟨b,rfl⟩ := represent a
  change cls (restrictCycles (move_continuous h 0) b) = cls b
  apply congrArg cls
  apply Subtype.ext
  funext x y
  have t (p : Sheet c) : move 0 p = p := by simp [move]
  exact congrArg₂ b.val (t x) (t y)

theorem action_add {c : Cochain X ℤ} (h : Closed c) (m n : ℤ) (a : H1 (Sheet c)) :
    actionOne h m (actionOne h n a) = actionOne h (m+n) a := by
  obtain ⟨b,rfl⟩ := represent a
  unfold actionOne
  rw [on_comp,on_class,on_class]
  apply congrArg cls
  apply Subtype.ext
  funext x y
  rw [add_comm]
  exact congrArg₂ b.val (move_add _ _ x) (move_add _ _ y)

def monodromy {c : Cochain X ℤ} (h : Closed c) : H1 (Sheet c) ≃ₗ[ℚ] H1 (Sheet c) where
  __ := actionOne h 1
  invFun := actionOne h (-1)
  left_inv a := (action_add h (-1) 1 a).trans (action_zero h a)
  right_inv a := (action_add h 1 (-1) a).trans (action_zero h a)

variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y]
variable (P : Ports Z X Y) {c : Cochain P.Space ℤ} (h : Closed c) (m : ℤ)
include h

theorem restrict_zero_move (u : H0 (Sheet c)) :
    (lifted P c).restrictZero (actionZero h m u) =
      ((actionZero (h.pullback P.left_continuous) m).prodMap
        (actionZero (h.pullback P.right_continuous) m)) ((lifted P c).restrictZero u) := rfl

theorem difference_zero_move
    (u : H0 (Sheet (pull c P.left)) × H0 (Sheet (pull c P.right))) :
    (lifted P c).differenceZero (((actionZero (h.pullback P.left_continuous) m).prodMap
        (actionZero (h.pullback P.right_continuous) m)) u) =
      actionZero ((h.pullback P.left_continuous).pullback P.a.continuous) m
        ((lifted P c).differenceZero u) := rfl

theorem connect_move (u : H0 (Sheet (pull (pull c P.left) P.l))) :
    (lifted P c).connect (actionZero ((h.pullback P.left_continuous).pullback P.a.continuous) m u) =
      actionOne h m ((lifted P c).connect u) := by
  obtain ⟨f,g,l,r,e⟩ := (lifted P c).jump u
  exact (lifted P c).connect_eq (a := restrictCycles (move_continuous h m)
    ((lifted P c).junction u)) ⟨f ∘ move m,g ∘ move m,
      l.pullback (move_continuous (h.pullback P.left_continuous) m),
      r.pullback (move_continuous (h.pullback P.right_continuous) m),
      fun z => e (move m z)⟩

theorem restrict_one_move (u : H1 (Sheet c)) :
    (lifted P c).restrictOne (actionOne h m u) =
      ((actionOne (h.pullback P.left_continuous) m).prodMap
        (actionOne (h.pullback P.right_continuous) m)) ((lifted P c).restrictOne u) := by
  obtain ⟨a,rfl⟩ := represent u
  rfl

theorem difference_one_move
    (u : H1 (Sheet (pull c P.left)) × H1 (Sheet (pull c P.right))) :
    (lifted P c).differenceOne (((actionOne (h.pullback P.left_continuous) m).prodMap
        (actionOne (h.pullback P.right_continuous) m)) u) =
      actionOne ((h.pullback P.left_continuous).pullback P.a.continuous) m
        ((lifted P c).differenceOne u) := by
  obtain ⟨u,v⟩ := u
  obtain ⟨a,rfl⟩ := represent u
  obtain ⟨b,rfl⟩ := represent v
  unfold UnionSquare.differenceOne
  rw [LinearMap.coprod_apply,LinearMap.coprod_apply,LinearMap.neg_apply,LinearMap.neg_apply,
    map_add,map_neg]
  rfl

end Jones.Arborescent.Pillow.Geometry.Alexander
