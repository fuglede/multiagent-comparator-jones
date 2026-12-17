import ArborescentTopology.CutParameter

/-!
# Deleting a gap with no identified parameter values
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {V J L : Set Boundary}

variable {α : Type} {a b c d t : ℝ} {z : Angle}

/-- A continuous circle on the sphere with its double values indexed by α. -/
structure Curve (α : Type) where
  run : Angle → Boundary
  cont : Continuous run
  l : α → Angle
  r : α → Angle
  left : Function.Injective l
  right : Function.Injective r
  disjoint : ∀ i j, l i ≠ r j
  cross : ∀ i, run (l i) = run (r i)
  pairs : ∀ x y, run x = run y → x = y ∨
    ∃ i, (x = l i ∧ y = r i) ∨ (x = r i ∧ y = l i)

variable (C : Curve α)

def Curve.Regular (s : Angle) := ∀ i, s ≠ C.l i ∧ s ≠ C.r i

def Curve.arc (a b : ℝ) := C.run '' gap a b

def Curve.Free (a b : ℝ) := ∀ z ∈ gap a b, C.Regular z

theorem Curve.at_regular {s z} (m : C.Regular s) (h : C.run s = C.run z) : s = z := by
  rcases C.pairs _ _ h with r|⟨i,⟨e,_⟩|⟨e,_⟩⟩
  · exact r
  · exact ((m i).1 e).elim
  exact ((m i).2 e).elim

theorem Curve.arc_conn (h : a < b) : IsConnected (C.arc a b) :=
  ((isConnected_Ioo h).image _ phase_quotient.continuous.continuousOn).image _ C.cont.continuousOn

theorem Curve.cut (h : a < b) (k : b < a+2) (m : C.Free a b) :
    ∃ T : Ties (Set.range C.run \ C.arc a b) α, T.Free := by
  let u := phase ∘ keep a b
  have v := keep_inj h k
  have w : (gap a b)ᶜ = Set.range u := gap_compl k
  have d : Set.range (C.run ∘ u) = Set.range C.run \ C.arc a b := by
    rw [Set.range_comp,← w]
    ext x
    constructor
    · rintro ⟨z,l,rfl⟩
      refine ⟨Set.mem_range_self _,?_⟩
      rintro ⟨p,t,e⟩
      exact l ((C.at_regular (m _ t) e) ▸ t)
    rintro ⟨⟨z,rfl⟩,j⟩
    exact ⟨z,fun k => j ⟨_,k,rfl⟩,rfl⟩
  choose L s using fun i => w.subset (show C.l i ∈ (gap a b)ᶜ from fun k => (m _ k i).1 rfl)
  choose R t using fun i => w.subset (show C.r i ∈ (gap a b)ᶜ from fun k => (m _ k i).2 rfl)
  have e (i) : C.run (u (L i)) = C.run (u (R i)) := by rw [s,t,C.cross]
  refine ⟨⟨_,C.cont.comp (phase_quotient.continuous.comp (keep_cont a b)),d,L,R,e,?_⟩,
    fun i j l => C.left ((s i).symm.trans ((congrArg u l).trans (s j))),
    fun i j l => C.right ((t i).symm.trans ((congrArg u l).trans (t j))),
    fun i j l => C.disjoint _ _ ((s i).symm.trans ((congrArg u l).trans (t j)))⟩
  intro g j x y f
  rcases C.pairs (u x) (u y) f with z|⟨i,⟨l,r⟩|⟨r,l⟩⟩
  · exact congrArg g (v z)
  · rw [v (l.trans (s _).symm),v (r.trans (t _).symm),j]
  rw [v (r.trans (t _).symm),v (l.trans (s _).symm),j]

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
