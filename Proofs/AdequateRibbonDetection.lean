import Proofs.RibbonSmoothingReturns
import Proofs.AdequateSecondSum

/-!
# Parallel saturation and unit-Jones detection at an adequate corner
-/

namespace Jones.Khovanov.Adequacy

open ConcreteCube ComponentGraph ResolutionComponents SmoothingOrientation
open RibbonGraph.SaddleTile
open RibbonGraph.SmoothingEmbedding (routed diagonalCorner parallel_saddle_face_count)

private def cornerOriented (b : Braid) (base : Bool) := orientedRows b.word (fun _ => base)

private def rowIndex (b : Braid) (base : Bool) (i : Fin b.word.length) : Fin (cornerOriented b base).length :=
  i.cast (orientedRows_length b.word (fun _ => base)).symm

private theorem rowIndex_injective (b : Braid) (base : Bool) : Function.Injective (rowIndex b base) :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin (cornerOriented b base).length => j.val) h)

private def crossingTag (b : Braid) (base : Bool) (i : Fin b.word.length) : Bool :=
  switchTag b.word[i.val].index.val (atCrossing b.word (fun _ => base) i).2

private def layerSelection (b : Braid) (base : Bool) (chosen : List (Fin b.word.length)) (tag : Bool) :=
  chosen.filter fun i => crossingTag b base i == tag

private theorem cornerOriented_at (b : Braid) (base : Bool) (i : Fin b.word.length) :
    (cornerOriented b base)[(rowIndex b base i).val] = atCrossing b.word (fun _ => base) i :=
  (List.getElem?_eq_some_iff.mp (rowAt_spec b.word (fun _ => base) i)).2

private theorem tagRows_eq (b : Braid) (base : Bool) (chosen : List (Fin b.word.length)) (tag : Bool) :
    tagRows (cornerOriented b base) (chosen.map (rowIndex b base)) tag =
      orientedRows b.word (switchedCode base (layerSelection b base chosen tag)) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < b.word.length
  · let i : Fin b.word.length := ⟨k,hk⟩
    change (tagRows (cornerOriented b base) (chosen.map (rowIndex b base)) tag)[(rowIndex b base i).val]? =
      (orientedRows b.word (switchedCode base (layerSelection b base chosen tag)))[i.val]?
    rw [tagRows_at, rowAt_spec, cornerOriented_at]
    have contains : (chosen.map (rowIndex b base)).contains (rowIndex b base i) = chosen.contains i := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_map]
      exact ⟨fun ⟨j,hj,eq⟩ => (rowIndex_injective b base eq) ▸ hj,
        fun hi => ⟨i,hi,rfl⟩⟩
    rw [contains]
    have flag : (chosen.contains i && (switchTag (atCrossing b.word (fun _ => base) i).1.val
        (atCrossing b.word (fun _ => base) i).2 == tag)) =
        decide (i ∈ layerSelection b base chosen tag) := by
      apply Bool.eq_iff_iff.mpr
      simp [layerSelection,crossingTag,atCrossing]
    rw [flag]
    by_cases inLayer : i ∈ layerSelection b base chosen tag
    · cases base <;> cases hs : b.word[i.val].sign <;> simp [atCrossing,switchedCode,hs,inLayer]
    · cases base <;> cases hs : b.word[i.val].sign <;> simp [atCrossing,switchedCode,hs,inLayer]
  · have length : (cornerOriented b base).length = b.word.length := orientedRows_length _ _
    rw [List.getElem?_eq_none (by simpa only [tagRows_length,length] using Nat.le_of_not_gt hk),
      List.getElem?_eq_none (by simpa only [orientedRows_length] using Nat.le_of_not_gt hk)]

private theorem diagonal_word (b : Braid) (base : Bool) (i : Fin b.word.length) (last : Bool) :
    diagonalCorner (cornerOriented b base) (rowIndex b base i) last =
      if last then (i.val+1,b.word[i.val].index.val+1) else (i.val,b.word[i.val].index.val) := by
  rw [diagonalCorner,cornerOriented_at]
  simp [rowIndex,atCrossing] <;> cases last <;> rfl

private theorem diagonal_rel (b : Braid) (base : Bool) (i j : Fin b.word.length) (left right : Bool) :
    Connected (closedEdges (routed (cornerOriented b base)))
      (diagonalCorner (cornerOriented b base) (rowIndex b base i) left)
      (diagonalCorner (cornerOriented b base) (rowIndex b base j) right) ↔
      (if left then (cornerEdge b.word base i).2 else (cornerEdge b.word base i).1) =
        (if right then (cornerEdge b.word base j).2 else (cornerEdge b.word base j).1) := by
  have point_valid (k : Fin b.word.length) (side : Bool) :
      (if side then (k.val+1,b.word[k.val].index.val+1) else (k.val,b.word[k.val].index.val)) ∈
        closedVertices b.gaps (cornerRows b.word base).length := by
    have row := k.isLt
    have col := b.word[k.val].index.isLt
    cases side <;> simp only [ite_true, Bool.false_eq_true, ite_false, cornerRows_length, mem_closedVertices] <;> omega
  rw [diagonal_word,diagonal_word]
  change Connected (closedEdges (cornerRows b.word base)) _ _ ↔ _
  rw [connected_iff_circleRepresentative_eq _ (point_valid i left) (point_valid j right)]
  cases left <;> cases right <;> rfl

private theorem nonempty_switch_bound (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (chosen : List (Fin b.word.length)) (nonempty : chosen ≠ []) :
    componentCount (rows b.word (switchedCode base chosen)) + 2 ≤
      componentCount (cornerRows b.word base) + chosen.length := by
  cases chosen with
  | nil => exact (nonempty rfl).elim
  | cons i rest =>
    have bound := extra_switches_bound b.word base [i] rest
    have count := single_corner_switch_count b base adequate i
    have code : switchedCode base (i :: rest) = switchedCode base (rest ++ [i]) := by
      funext a
      simp [switchedCode,or_comm]
    rw [code,List.length_cons]
    omega

private theorem exists_append_one {α : Type} (xs : List α) (nonempty : xs ≠ []) :
    ∃ ys a, xs = ys ++ [a] := by
  induction xs with
  | nil => exact (nonempty rfl).elim
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨[],a,rfl⟩
    | cons h t =>
      obtain ⟨ys,b,eq⟩ := ih (by simp)
      exact ⟨a :: ys,b,congrArg (List.cons a) eq⟩

private theorem ribbon_parallel_count (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) (nonempty : chosen ≠ [])
    (parallel : ∃ e : Edge, ∀ i ∈ chosen, orderEdge (cornerEdge b.word base i) = e) :
    let rs := cornerOriented b base
    let rot := RibbonGraph.Cylinder.rotation b.gaps (3*rs.length)
    rot.faceCount (augmentedBands rs (chosen.map (rowIndex b base))) + 2 =
      rot.faceCount (RibbonGraph.SmoothingEmbedding.smoothingBands rs) + chosen.length := by
  obtain ⟨rest,first,rfl⟩ := exists_append_one chosen nonempty
  let rs := cornerOriented b base
  let liftRow := rowIndex b base
  have injective := rowIndex_injective b base
  have distinct : ((rest.map liftRow) ++ [liftRow first]).Nodup := by
    have mapped : ((rest ++ [first]).map liftRow).Nodup :=
      List.pairwise_map.mpr (nd.imp (fun ne eq => ne (injective eq)))
    simpa [List.map_append] using mapped
  have different : ¬ Connected (closedEdges (routed rs))
      (diagonalCorner rs (liftRow first) false) (diagonalCorner rs (liftRow first) true) :=
    fun path => cornerEdge_ne_of_adequate b base adequate first ((diagonal_rel b base first first false true).mp path)
  obtain ⟨edge,uniform⟩ := parallel
  have allParallel (r : Fin rs.length) (hr : r ∈ rest.map liftRow) :
      (Connected (closedEdges (routed rs)) (diagonalCorner rs r false) (diagonalCorner rs (liftRow first) false) ∧
       Connected (closedEdges (routed rs)) (diagonalCorner rs r true) (diagonalCorner rs (liftRow first) true)) ∨
      (Connected (closedEdges (routed rs)) (diagonalCorner rs r false) (diagonalCorner rs (liftRow first) true) ∧
       Connected (closedEdges (routed rs)) (diagonalCorner rs r true) (diagonalCorner rs (liftRow first) false)) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    have same := (uniform i (List.mem_append_left _ hi)).trans
      (uniform first (List.mem_append_right _ (by simp))).symm
    rcases orderEdge_eq_iff.mp same with he | he
    · exact .inl ⟨(diagonal_rel b base i first false false).mpr (congrArg Prod.fst he),
        (diagonal_rel b base i first true true).mpr (congrArg Prod.snd he)⟩
    · exact .inr ⟨(diagonal_rel b base i first false true).mpr (congrArg Prod.fst he),
        (diagonal_rel b base i first true false).mpr (congrArg Prod.snd he)⟩
  have count := parallel_saddle_face_count rs (liftRow first) (rest.map liftRow) distinct different allParallel
  dsimp only [rs, liftRow] at count ⊢
  simp only [augmentedBands,List.map_append,List.map_map,List.map_cons,List.map_nil,
    List.append_assoc,List.singleton_append,List.length_append,List.length_cons,List.length_nil,List.length_map] at count ⊢
  omega

private theorem switched_empty {m : Nat} (base : Bool) :
    switchedCode (m := m) base [] = fun _ => base := by
  funext i
  simp [switchedCode]

private theorem switched_of_perm {m : Nat} (base : Bool) {left right : List (Fin m)} (h : left.Perm right) :
    switchedCode base left = switchedCode base right := by
  funext i
  simp only [switchedCode,h.mem_iff]

/-- Every nonempty selection from a single parallel class attains the
circle-count bound at an adequate corner. -/
theorem parallel_switch_count (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) (nonempty : chosen ≠ [])
    (parallel : ∃ e : Edge, ∀ i ∈ chosen, orderEdge (cornerEdge b.word base i) = e) :
    componentCount (rows b.word (switchedCode base chosen)) + 2 =
      componentCount (cornerRows b.word base) + chosen.length := by
  let rs := cornerOriented b base
  let rot := RibbonGraph.Cylinder.rotation b.gaps (3*rs.length)
  let pick := chosen.map (rowIndex b base)
  let yes := layerSelection b base chosen true
  let no := layerSelection b base chosen false
  let v := componentCount (cornerRows b.word base)
  have matched : pick.Nodup := List.pairwise_map.mpr (nd.imp (fun ne eq => ne (rowIndex_injective b base eq)))
  have count : rot.faceCount (augmentedBands rs pick) =
      componentCount (rows b.word (switchedCode base yes)) + componentCount (rows b.word (switchedCode base no)) := by
    have split := face_count_two_smoothings rs matched
    change rot.faceCount (augmentedBands rs pick) =
      componentCount (routed (tagRows (cornerOriented b base) (chosen.map (rowIndex b base)) true)) +
        componentCount (routed (tagRows (cornerOriented b base) (chosen.map (rowIndex b base)) false)) at split
    rw [tagRows_eq,tagRows_eq] at split
    exact split
  have original : rot.faceCount (RibbonGraph.SmoothingEmbedding.smoothingBands rs) = v + v := by
    have split := face_count_two_smoothings rs (selected := []) List.Pairwise.nil
    change rot.faceCount (RibbonGraph.SmoothingEmbedding.smoothingBands rs) =
      componentCount (routed (tagRows (cornerOriented b base) ([].map (rowIndex b base)) true)) +
        componentCount (routed (tagRows (cornerOriented b base) ([].map (rowIndex b base)) false)) at split
    rw [tagRows_eq,tagRows_eq]
      at split
    rw [show layerSelection b base [] true = [] from rfl, show layerSelection b base [] false = [] from rfl,
      switched_empty] at split
    exact split
  have ribbon : rot.faceCount (augmentedBands rs pick) + 2 =
      rot.faceCount (RibbonGraph.SmoothingEmbedding.smoothingBands rs) + chosen.length :=
    ribbon_parallel_count b base adequate chosen nd nonempty parallel
  rw [count,original] at ribbon
  have partition : (yes ++ no).Perm chosen := by
    have good : (fun i => crossingTag b base i == true) = crossingTag b base := by
      funext i
      cases crossingTag b base i <;> rfl
    have bad : (fun i => crossingTag b base i == false) = fun i => !(crossingTag b base i) := by
      funext i
      cases crossingTag b base i <;> rfl
    simpa only [yes,no,layerSelection,good,bad] using List.filter_append_perm (crossingTag b base) chosen
  by_cases emptyY : yes = []
  · rw [emptyY,List.nil_append] at partition
    have code := switched_of_perm base partition
    rw [emptyY,switched_empty,code] at ribbon
    change _ = v + chosen.length
    change v + componentCount (rows b.word (switchedCode base chosen)) + 2 = _ at ribbon
    omega
  by_cases emptyN : no = []
  · rw [emptyN,List.append_nil] at partition
    have code := switched_of_perm base partition
    rw [emptyN,switched_empty,code] at ribbon
    change _ = v + chosen.length
    change componentCount (rows b.word (switchedCode base chosen)) + v + 2 = _ at ribbon
    omega
  have len := partition.length_eq
  rw [List.length_append] at len
  have hi := nonempty_switch_bound b base adequate yes emptyY
  have lo := nonempty_switch_bound b base adequate no emptyN
  change _ ≤ v + yes.length at hi
  change _ ≤ v + no.length at lo
  omega

theorem parallel_count_saturated (b : Braid) (base : Bool) (adequate : IsAdequateAt b base) :
    ParallelCountSaturated b base := by
  intro bits nonempty parallel
  have count := parallel_switch_count b base adequate (selectedCrossings base bits)
    ((List.nodup_finRange _).filter _) nonempty parallel
  rwa [switchedCode_selectedCrossings] at count

/-- The second coefficient at either adequate corner is the corner sign
times one less than the number of circles, minus the reduced edge count
inside the same signed factor. -/
theorem adequate_second_coefficient (b : Braid) (base : Bool) (adequate : IsAdequateAt b base) :
    reducedChainEulerCoefficient b (secondQuantum b base) =
      cornerSign b base * (((cornerGraphVertices b.word base).length : Int) - 1 -
        (reducedCornerEdges b.word base).length) :=
  adequate_second_coefficient_of_parallel_count b base adequate (parallel_count_saturated b base adequate)

/-- Unit Jones detects the unknot for braid closures that are adequate
at either constant smoothing. -/
theorem detects_for_adequate_corner (b : Braid) (knot : IsKnot b) (base : Bool)
    (adequate : IsAdequateAt b base) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  detects_for_adequate_corner_of_second_coefficient b knot base adequate unit
    (adequate_second_coefficient b base adequate)

end Jones.Khovanov.Adequacy
