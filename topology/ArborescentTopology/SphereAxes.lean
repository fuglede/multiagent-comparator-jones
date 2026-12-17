import ArborescentTopology.ExchangedBand

/-!
# The exchanged cover has the standard local branch model, including on the cutting sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Direct Graph
open ProductSphere (Surface first second on_edge pack equal invol project)
attribute [local irreducible] Ball.pt hem

variable {A B : Set Ball} {K L : Set RoundThree}

variable {d : I} {W : Type} [TopologicalSpace W] {r : W → RoundThree} {τ : W → W}

variable {W' : Type} [TopologicalSpace W'] {r' : W' → RoundThree} {τ' : W' → W'}

variable (a : Bridge r τ d) (b : Bridge r' τ' d) (k : BranchMap r τ K) (l : BranchMap r' τ' L)

include a k in
theorem Bridge.full (z : W) (h : (d:ℝ) ≤ girth (r z)) : z ∈ Set.range a.put := by
  obtain ⟨y,e⟩ := surface_cover.quotient.surjective (r z)
  let u : thick d := ⟨y,by change (d:ℝ) ≤ girth (surfaceMap y);rwa [e]⟩
  have t : r z = r (a.put u) := e.symm.trans (a.over u).symm
  rcases (k.orbit _ _).mp t with l|l
  · exact ⟨_,l.symm⟩
  exact ⟨_,(a.swap u).trans l.symm⟩

include a k in
theorem Bridge.local_axis (z : W) (e : τ z = z) (v : girth (r z) = 1) : Axis τ z := by
  have h : (d:ℝ) < girth (r z) := by rw [v];exact a.bound
  obtain ⟨u,rfl⟩ := a.full k z h.le
  have t : Set.range a.put ∈ 𝓝 (a.put u) := by
    filter_upwards [(girth_continuous.comp k.quotient.continuous).continuousAt
      (lt_mem_nhds h)] with y g
    exact a.full k _ (le_of_lt g)
  apply Axis.push a.embed t a.swap
  have g : Set.range (Subtype.val : thick d → Surface) ∈ 𝓝 u.val := by
    rw [a.over] at h
    rw [Subtype.range_coe]
    filter_upwards [(girth_continuous.comp surface_cover.quotient.continuous).continuousAt
      (lt_mem_nhds h)] with y m
    exact le_of_lt (show (d:ℝ) < girth (surfaceMap y) from m)
  have p := a.embed.injective ((a.swap u).trans e)
  exact Axis.pull IsEmbedding.subtypeVal g (ρ := invol) (fun _ => rfl)
    (ProductSphere.standard _ (congrArg Subtype.val p))

theorem inside_side (k : BranchMap r τ K) (j : Standard τ) (i : Bool)
    (x : sideOf r i) (h : x.val ∉ sideOf r (!i)) (e : sideDeck k i x = x) :
    Axis (sideDeck k i) x := by
  have t : Set.range (Subtype.val : sideOf r i → W) ∈ 𝓝 x.val := by
    rw [Subtype.range_coe]
    filter_upwards [(side_closed k (!i)).isOpen_compl.mem_nhds h] with z u
    have H : z ∈ sideOf r false ∨ z ∈ sideOf r true :=
      hemisphere_span (Homeomorph.refl _) (r z)
    cases i
    · exact H.resolve_right u
    exact H.resolve_left u
  exact Axis.pull IsEmbedding.subtypeVal t (ρ := τ) (fun _ => rfl) (j _ (congrArg Subtype.val e))

variable [CompactSpace W] [T2Space W] [CompactSpace W'] [T2Space W']

theorem crossed_standard {J : Set RoundThree}
    (m : BranchMap (crossedMap a b) (crossedDeck a b k l) J) (p : Standard τ) (q : Standard τ') :
    Standard (crossedDeck a b k l) := by
  have := side_compact k false
  have := side_compact l true
  let P := crossingSphere a b
  intro z e
  by_cases v : z ∈ Set.range P.left
  · by_cases w : z ∈ Set.range P.right
    · have h := crossed_sides a b k l z
      exact (exchanged a b k l).local_axis m z e (median_level ⟨h.1.mpr v,h.2.mpr w⟩)
    obtain ⟨x,rfl⟩ := v
    have j : Set.range P.left ∈ 𝓝 (P.left x) :=
      mem_of_superset ((isCompact_range P.right_continuous).isClosed.isOpen_compl.mem_nhds w)
        (fun y h => (P.sides y).resolve_right h)
    apply Axis.push (τ := sideDeck k false) P.left_embedding j (fun _ => rfl)
    exact inside_side k p _ x (fun u => w (toward_right a b k x u)) (P.left_inj e)
  obtain ⟨y,rfl⟩ := (P.sides z).resolve_left v
  have j : Set.range P.right ∈ 𝓝 (P.right y) :=
    mem_of_superset ((isCompact_range P.left_continuous).isClosed.isOpen_compl.mem_nhds v)
      (fun z h => (P.sides z).resolve_left h)
  apply Axis.push (τ := sideDeck l true) P.right_embedding j (fun _ => rfl)
  exact inside_side l q _ y (fun u => v (toward_left a b l y u)) (P.right_inj e)

end Jones.Arborescent.Pillow.Geometry.Comparison
