import ArborescentTopology.DiskMarks

/-!
# Primeness of every example under arbitrary collared ball decompositions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Set Ball Comparison Direct SumBall Diagram
open Weave (Pairs)

variable {n p : ℕ} {A B : Set Ball} {K L M : Set RoundThree}

theorem segment_connected {x y : Ball} (s : Segment A x y) : IsConnected A := by
  obtain ⟨f,_,rfl⟩ := s
  exact isConnected_range f.continuous

theorem family_straight (a : 0 < n) (k : p ≤ n)
    (u : StandardNear A poles) (w : StandardNear B poles)
    (d : Pairs (halves A B) (Series.knot n p)) :
    Relative A rays ∨ Relative B rays := by
  have s := ((Series.family n a).1 ⟨p,by omega⟩).1
  obtain ⟨g,b⟩ := d.symm
  have c := halves_segments u w (b ▸ s.image g)
  obtain ⟨f,h⟩ := d.trans (Pairs.ambient (family_pair_move n p).symm)
  obtain ⟨i,q⟩ := family_separated a k u w h
  obtain ⟨K,t⟩ := family_caps a k
  have e := f.isEmbedding.comp (hemi_embed i)
  have o : IsOpen ((f ∘ hemi i) '' Ball.edgeᶜ) := by
    rw [Set.image_comp]
    exact f.isOpenMap _ (half_open _)
  have j (x) : (f ∘ hemi i) x ∈ halves (tangles n p false) (tangles n p true) ↔
      x ∈ (if i then B else A) := by
    rw [← family_halves,← h,Function.comp_apply,Screen.in_image,f.symm_apply_apply,half_mem u w]
  cases i
  · exact .inl (separated_straight t e o q j (segment_connected c.1) u)
  exact .inr (separated_straight t e o q j (segment_connected c.2) w)

theorem diameter_unknotted : Unknotted (halves rays rays) := by
  have b : Unknotted (halves (SumBall.join Ball.flat (cap Patch.half)) rays) :=
    (long_cap Ball.flat).symm.trans Trimming.empty
  have a := b
  rw [halves_round] at a
  have t := straight_arc (long_ends collared_flat) a
  rw [halves_round]
  exact ((link_relative t (Relative.refl rays)).transport Three.round).symm.trans a

theorem restored_unknot (a : Relative A rays) : Unknotted (halves A rays) := by
  have b : Ambient (halves A rays) (halves rays rays) := by
    rw [halves_round,halves_round]
    exact (link_relative a (Relative.refl _)).transport Three.round
  exact b.trans diameter_unknotted

theorem family_unknot_half (a : 0 < n) (k : p ≤ n)
    (u : StandardNear A poles) (w : StandardNear B poles)
    (d : Pairs (halves A B) (Series.knot n p)) :
    Unknotted (halves A rays) ∨ Unknotted (halves B rays) :=
  (family_straight a k u w d).imp restored_unknot restored_unknot

/-- Pair homeomorphisms are allowed in the definition of the two restored
summands, in either orientation. Neither requires a diagram. -/
def PrimePair (K : Set RoundThree) :=
  IsCircle K ∧ ¬ Pairs K (Equator : Set RoundThree) ∧ ∀ {L M}, BallSum K L M →
    Pairs L (Equator : Set RoundThree) ∨ Pairs M (Equator : Set RoundThree)

theorem family_prime_pair (a : 0 < n) (k : p ≤ n) : PrimePair (Series.knot n p) := by
  refine ⟨((Series.family n a).1 ⟨p,by omega⟩).1,?_,?_⟩
  · intro d
    obtain ⟨e,h⟩ := d.symm
    have q := ProductSphere.cover.transport e
    rw [h] at q
    exact (family_group a k q ProductSphere.standard).2.1.false ProductSphere.toRound
  rintro L M ⟨_,A,B,e,f,g,u,w,v,z,j⟩
  rcases family_straight a k u w ⟨e,v⟩ with r|r
  · exact .inl (Pairs.trans (Pairs.symm ⟨f,z⟩) (straight_pair r))
  exact .inr (Pairs.trans (Pairs.symm ⟨g,j⟩) (straight_pair r))

end Jones.Arborescent.Pillow.Geometry.Brown
