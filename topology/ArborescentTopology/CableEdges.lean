import ArborescentTopology.CableVisits

/-!
# Naming every piece of both oriented copies between consecutive crossings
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

variable {n m : ℕ}

open Patch CircuitOrder

abbrev Wire (n m : ℕ) := Threads n ⊕ Fin m × Bool

def before : Step n m → Bool → Wire n m
  | inl (i,false),b => inl (strand (some i) b)
  | inl (i,true),b => inl (inner i.1 i.2 b)
  | inr j,b => Fin.cases (inl (strand none b)) (fun k => inr (k,b)) j

theorem before_pick (p : Sockets n) (b : Bool) :
    before (m:=m) (pick p) b = inl (strand p b) := by
  cases p <;> rfl

theorem before_full (v : Wire n m) : ∃ w b, before w b = v := by
  rcases v with ⟨p|i,b⟩|⟨j,b⟩
  · exact ⟨pick p,b,before_pick p b⟩
  · exact ⟨inl (i,true),b,rfl⟩
  exact ⟨inr j.succ,b,by simp [before]⟩

namespace Route

def enter (R : Route n) (i : Event n m × Bool) : Wire n m :=
  before (if copy i then R.advance (position i) else position i) (copy i)

def exit (R : Route n) (i : Event n m × Bool) : Wire n m :=
  before (if copy i then position i else R.advance (position i)) (copy i)

theorem enter_all (R : Route n) (t : Function.Surjective (R.advance (m:=m))) :
    Function.Bijective (R.enter (m:=m)) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  constructor
  · intro y
    obtain ⟨i,b,rfl⟩ := before_full y
    obtain ⟨j,a⟩ : ∃ j, (if b then R.advance j else j) = i := by
      cases b
      · exact ⟨i,rfl⟩
      exact t i
    obtain ⟨w,u⟩ := lookup.surjective (j,b)
    have l : position w = j := congrArg Prod.fst u
    have r : copy w = b := congrArg Prod.snd u
    exact ⟨w,by rw [enter,l,r,a]⟩
  simp [Event,Wire,Threads,Names,Sockets,Port]
  ring

end Route

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
