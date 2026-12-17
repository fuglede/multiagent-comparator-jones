import ArborescentTopology.RibbonReversed

/-!
# Reading the two cable closures independently at each endpoint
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

variable {A B : Network} {C D : OpenBand} {U V : PairData} {s t : Bool}

open Cabling

variable {R T : Frame} {i j : ℤ}

def ReadsAt (R : Frame) (i : ℤ) (A : Network) (C : OpenBand) (s : Bool) :=
  ∃ (ι : Type) (_ : Fintype ι) (D : Sampling.Plan ι) (G : Source → Space),
    Drawn G D ∧ Represents A C s D.pair ∧ Deforms G ((R.twist i).twin 1)

theorem ReadsAt.matching (p : ReadsAt R i A C s) (q : ReadsAt T j B D t)
    (h : R.Related T i j) : Matched A B C D s t := by
  obtain ⟨_,_,_,G,u,v,g⟩ := p
  obtain ⟨_,_,_,H,w,y,l⟩ := q
  obtain ⟨b,k⟩ := h 1 one_pos 1 one_pos
  have f : Deforms G (H ∘ direction b) :=
    g.trans (k.trans (l.symm.pre (relabel_cont _ _)
      (byCircle_inj fun _ => (turnBack b).injective)))
  exact ⟨_,_,v,y,u.oriented w f rfl⟩

def AdjacentAt (R : Frame) (i : ℤ) (A : Network) :=
  ∃ C : OpenBand, (ReadsAt R i A C false ∧ ReadsAt R (i+1) A C true) ∨
    (ReadsAt R i A C true ∧ ReadsAt R (i+1) A C false)

theorem AdjacentAt.tracks (p : AdjacentAt R i A) (q : AdjacentAt T j B)
    (h : (R.Related T i j ∧ R.Related T (i+1) (j+1)) ∨
      (R.Related T i (j+1) ∧ R.Related T (i+1) j)) : ∃ C D, Tracks A B C D := by
  obtain ⟨C,c⟩ := p
  obtain ⟨D,d⟩ := q
  refine ⟨C,D,aligned ?_⟩
  rcases h with ⟨u,v⟩|⟨u,v⟩ <;> rcases c with ⟨m,n⟩|⟨m,n⟩ <;> rcases d with ⟨k,l⟩|⟨k,l⟩
  · exact .inl ⟨m.matching k u,n.matching l v⟩
  · exact .inr ⟨n.matching l v,m.matching k u⟩
  · exact .inr ⟨m.matching k u,n.matching l v⟩
  · exact .inl ⟨n.matching l v,m.matching k u⟩
  · exact .inr ⟨n.matching k v,m.matching l u⟩
  · exact .inl ⟨m.matching l u,n.matching k v⟩
  · exact .inl ⟨n.matching k v,m.matching l u⟩
  exact .inr ⟨m.matching l u,n.matching k v⟩

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
