import ArborescentTopology.RibbonNetwork

/-!
# Closing a doubled crossing circuit at the cut
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

structure OpenBand where
  names : Type
  [finite : Fintype names]
  ends : Site names
  rest : List (Gate names)
  caps : ∀ (y : ℝ) (α : Type) [Fintype α], Palette y α →
    total y α (network names (ends.along rest)) = delta y

attribute [instance] OpenBand.finite

def OpenBand.positive (C : OpenBand) := network _ (C.ends.over :: C.rest)
def OpenBand.negative (C : OpenBand) := network _ (C.ends.under :: C.rest)

theorem OpenBand.smoothing (C : OpenBand) (t : x ≠ 0) :
    value (C.ends.along C.rest) x = delta x := by
  refine (laurent _).test Laurent.delta ?_ t
  intro y α _ h
  unfold value
  rw [← Network.test _ h,C.caps y α h]

theorem OpenBand.skein (C : OpenBand) (t : x ≠ 0) :
    x⁻¹^2*C.positive.value x - x^2*C.negative.value x = (x⁻¹-x)*delta x := by
  have p := Model.skein C.ends C.rest t
  rw [C.smoothing t] at p
  exact p

abbrev Port (ι : Type) := Option (ι × Bool)

def joining (a : Port ι) : Site (Names ι (Port ι)) :=
  ⟨strand none false,strand a true,strand a false,strand none true⟩

def endsAt (a : Port ι) : List (Gate (Port ι × Bool)) :=
  [.wire (none,false) (none,true), .wire (a,true) (a,false)]

theorem ends_weight (x : ℝ) (a : Port ι) (f : Port ι → Pair α) :
    weightList x ((parallelColors _ _).symm f) (endsAt a) = cup (f a) * cup (f none) := by
  rw [mul_comm,cup,cup,same_symm (f a).1]
  simp only [endsAt,weightList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Gate.cost]
  rfl

variable [Fintype ι] [DecidableEq ι] {o : ι × Bool → Port ι} {a : ι × Bool}

def Spine.band (p : Spine o a) (s : ι → Bool) : OpenBand where
  names := Names ι (Port ι)
  ends := joining (some a)
  rest := bundle s some o
  caps y α _ h := by
    change total y α (withEnds s some o (endsAt (some a))) = _
    rw [total_ends,← p.double h s,Ribbon.capped]
    simp only [ends_weight,mul_right_comm (cup _) (cup _)]

def emptyBand : OpenBand where
  names := Bool
  ends := ⟨false,true,false,true⟩
  rest := []
  caps y α _ h := by
    have b : (fun a c : Bool => Classical.propDecidable (a = c)) =
        (inferInstance : DecidableEq Bool) := Subsingleton.elim _ _
    rw [total_network,b,← Equiv.sum_comp (Equiv.boolArrowEquivProd α).symm,h.size,← cup_close]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Site.along,weightList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,Gate.cost,cup]
    rw [same_symm f.1]
    exact congrArg (· * same f.2 f.1) (same_symm f.1 f.2)

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
