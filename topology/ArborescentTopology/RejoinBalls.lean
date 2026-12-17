import ArborescentTopology.StandardManifold

/-!
# Joining standard branched doubles of the two restored knots
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Direct Graph
open ProductSphere (Surface first second on_edge pack equal invol project)
attribute [local irreducible] Ball.pt hem

variable {A B : Set Ball} {K L M : Set RoundThree}
    {d c : I} {W : Type} [TopologicalSpace W] {r : W → RoundThree} {τ : W → W}

def Bridge.trim (a : Bridge r τ d) (k : d ≤ c) (l : c < 1) : Bridge r τ c :=
  let e : thick c ⊆ thick d := fun _ h => le_trans (show (d:ℝ) ≤ c from k) h
  ⟨l,a.put ∘ Set.inclusion e,a.embed.comp (IsEmbedding.inclusion e),
    fun z => a.over (Set.inclusion e z),fun z => a.swap (Set.inclusion e z)⟩

theorem admissible {s : W → RoundThree} {δ : W → W} [CompactSpace W] [T2Space W]
    (k : BranchMap s δ K) (j : Standard δ) (u : K.Nonempty) : AdmissibleCover K :=
  ⟨_,_,inferInstance,inferInstance,_,_,k,j,j.extension k,(j.manifold k u).paths⟩

theorem admit_halves (a : StandardNear A poles) (b : StandardNear B poles)
    (u : (halves A B).Nonempty)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {s : X → RoundThree} {δ : X → X}
    {t : Y → RoundThree} {η : Y → Y}
    (p : BranchMap s δ (halves A rays)) (i : Standard δ)
    (q : BranchMap t η (halves rays B)) (j : Standard η) :
    AdmissibleCover (halves A B) := by
  obtain ⟨c,⟨F⟩⟩ := bridge a radial_edge p i
  obtain ⟨d,⟨G⟩⟩ := bridge radial_edge b q j
  have n := max_lt F.bound G.bound
  let f := F.trim (le_max_left _ _) n
  let g := G.trim (le_max_right _ _) n
  have m := restore_halves f p g q a radial_edge radial_edge b
  have := side_compact p false
  have := side_compact q true
  exact admissible m (crossed_standard f g p q m i j) u

theorem rejoin (h : BallSum K L M) (l : AdmissibleCover L) (m : AdmissibleCover M) :
    AdmissibleCover K := by
  obtain ⟨_,_,_,_,_,_,p,i,_⟩ := l
  obtain ⟨_,_,_,_,_,_,q,j,_⟩ := m
  obtain ⟨v,A,B,e,f,g,a,b,t,u,w⟩ := h
  have s := p.transport f.symm
  have z := (q.transport g.symm).transport swapBalls
  rw [← u,Screen.image_inverse] at s
  rw [← w,Screen.image_inverse,swap_halves] at z
  have c := v.image e.symm
  rw [← t,Screen.image_inverse] at c
  obtain ⟨_,_,_,_,_,_,k,y,_⟩ := admit_halves a b c.connected.nonempty s i z j
  have d := k.transport e
  rw [t] at d
  exact admissible d y v.connected.nonempty

theorem split_iff (h : BallSum K L M) :
    AdmissibleCover K ↔ AdmissibleCover L ∧ AdmissibleCover M := by
  refine ⟨?_,fun a => rejoin h a.1 a.2⟩
  rintro ⟨_,_,_,_,_,_,d,j,l,_⟩
  exact h.covers d j l

end Jones.Arborescent.Pillow.Geometry.Comparison
