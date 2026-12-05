import Proofs.DisjointCapSwitch
import Proofs.KhovanovAdequacy

/-!
# Adequacy from adjacent identical crossings or isolated cap gaps

The criterion is local at each crossing of a homogeneous braid.
Two consecutive caps at one generator enclose a circle regardless
of how caps at other gaps interact.
-/

namespace Jones.AdjacentTwistAdequacy

open Khovanov.Adequacy DisjointCapSwitch

/-- The Artin generator appearing at any fixed gap has a uniform sign. -/
def HomogeneousGenerators (w : BraidWord n) : Prop :=
  ∀ c ∈ w, ∀ d ∈ w, c.index = d.index → c.sign = d.sign

/-- No generator with the same sign at an adjacent gap shares a column pair
with this crossing. -/
def Isolated (w : BraidWord n) (c : Crossing n) : Prop :=
  ∀ d ∈ w, d.sign = c.sign → d.index ≠ c.index →
    c.index.val+1 < d.index.val ∨ d.index.val+1 < c.index.val

/-- The crossing at `r` has an immediate identical neighbor in the word. -/
def HasNeighbor (w : BraidWord n) (r : Nat) (c : Crossing n) : Prop :=
  ∃ j, (j+1 = r ∨ r+1 = j) ∧ w[j]? = some c

private theorem cap_flag_injective (base : Bool) {s t : Sign}
    (sc : cornerCup base s = true) (tc : cornerCup base t = true) : s = t := by
  cases base <;> cases s <;> cases t <;> simp_all [cornerCup]

private theorem count_corner_pair (w : BraidWord n) (uniform : HomogeneousGenerators w)
    (base : Bool) (a : Crossing n) (member : a ∈ w) (cup : cornerCup base a.sign = true) :
    (cornerRows base w).count (a.index,true) = (w.map Crossing.index).count a.index := by
  simp only [cornerRows,List.count_eq_countP,List.countP_map,Function.comp_def]
  apply List.countP_congr
  intro b inWord
  simp only [beq_iff_eq,Prod.mk.injEq]
  constructor
  · exact And.left
  · intro same
    exact ⟨same,by rw [uniform b inWord a member same,cup]⟩

/-- On a homogeneous word, switching a vertical row of a constant state
merges two circles. It suffices to check switches at cap rows. -/
theorem adequate_corner_of_cap_merges (w : BraidWord n) (uniform : HomogeneousGenerators w) (base : Bool)
    (merges : ∀ r i, (cornerRows base w)[r]? = some (i,true) →
      componentCount (((cornerRows base w).set r (i,false)).map SmoothingOrientation.toRouting) + 1 =
        componentCount ((cornerRows base w).map SmoothingOrientation.toRouting)) :
    IsAdequateAt ⟨n,w⟩ base := by
  apply adequateAt_of_corner_switch
  intro r i cup hr
  change (cornerRows base w)[r]? = some (i,cup) at hr
  cases cup
  · apply merge_if_no_cap _ hr
    intro found
    obtain ⟨c,hc,ec⟩ := List.mem_map.mp (List.mem_of_getElem? hr)
    obtain ⟨d,hd,ed⟩ := List.mem_map.mp found
    have same : d.index = c.index := (congrArg Prod.fst ed).trans (congrArg Prod.fst ec).symm
    have cap : cornerCup base d.sign = true := congrArg Prod.snd ed
    have vert : cornerCup base c.sign = false := congrArg Prod.snd ec
    rw [uniform d hd c hc same,vert] at cap
    contradiction
  · exact merges r i hr

/-- A constant smoothing state is adequate if every cap row has a matching
neighbor or is repeated at a gap whose column pair is isolated among the caps. -/
theorem adequate_corner (w : BraidWord n) (uniform : HomogeneousGenerators w) (base : Bool)
    (localCover : ∀ r c, w[r]? = some c → cornerCup base c.sign = true →
      HasNeighbor w r c ∨ (2 ≤ (w.map Crossing.index).count c.index ∧ Isolated w c)) :
    IsAdequateAt ⟨n,w⟩ base := by
  apply adequate_corner_of_cap_merges w uniform base
  intro r i hr
  obtain ⟨c,atCrossing⟩ : ∃ c, w[r]? = some c := by
    change (w.map _)[r]? = some (i,true) at hr
    rw [List.getElem?_map] at hr
    cases eq : w[r]? with
    | none => simp [eq] at hr
    | some c => exact ⟨c,rfl⟩
  have he : (c.index,cornerCup base c.sign) = (i,true) := by
    simpa [cornerRows,List.getElem?_map,atCrossing] using hr
  have index : c.index = i := congrArg Prod.fst he
  have flag : cornerCup base c.sign = true := congrArg Prod.snd he
  have hc := List.mem_of_getElem? atCrossing
  rcases localCover r c atCrossing flag with ⟨j,adjacent,atNeighbor⟩ | ⟨repeated,isolated⟩
  · have neighbor : (cornerRows base w)[j]? = some (i,true) := by
      simp [cornerRows,List.getElem?_map,atNeighbor,index,flag]
    exact merge_if_neighbor_cap _ hr neighbor adjacent
  · have count := count_corner_pair w uniform base c hc flag
    rw [index] at count
    apply merge_if_repeated_isolated_cap _ hr _ (by rwa [count,← index])
    intro j hj distinct
    obtain ⟨d,hd,ed⟩ := List.mem_map.mp hj
    have dj : d.index = j := congrArg Prod.fst ed
    have cap : cornerCup base d.sign = true := congrArg Prod.snd ed
    simpa only [dj,index] using isolated d hd (cap_flag_injective base cap flag)
      (by simpa only [dj,index] using distinct)

/-- A nonempty homogeneous braid cannot have unit Jones coefficients if each
crossing either has a matching neighbor or repeats at an isolated gap. -/
theorem jones_ne_one (w : BraidWord n) (uniform : HomogeneousGenerators w)
    (localCover : ∀ r c, w[r]? = some c →
      HasNeighbor w r c ∨ (2 ≤ (w.map Crossing.index).count c.index ∧ Isolated w c))
    (nonempty : w ≠ []) : jonesCoefficient ⟨n,w⟩ ≠ oneCoefficient := by
  have adequate (base : Bool) := adequate_corner w uniform base (fun r c atCrossing _ => localCover r c atCrossing)
  intro unit
  exact nonempty (word_eq_nil_of_jones_unit _ (hasSaddleBound _) (adequate false) (adequate true) unit)

end Jones.AdjacentTwistAdequacy
