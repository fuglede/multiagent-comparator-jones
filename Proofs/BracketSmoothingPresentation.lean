import Proofs.BracketPortSymmetry
import Proofs.BoundedMergeSort

/-! Crossing presentations can be compared by their two weighted pairs of
undirected smoothing edges. -/

namespace Jones.PortBracket

private def aSmoothing (c : Crossing) : List Edge :=
  if c.sign = .positive then c.through else c.capCup

private def inverseASmoothing (c : Crossing) : List Edge :=
  if c.sign = .positive then c.capCup else c.through

private theorem stateSum_channels (c : Crossing) (cs : List Crossing)
    (f : List Edge → Int → Int) : stateSum (c :: cs) f =
      stateSum cs (fun edges e => f (aSmoothing c ++ edges) (e+1)) +
      stateSum cs (fun edges e => f (inverseASmoothing c ++ edges) (e-1)) := by
  cases h : c.sign <;>
    simp [stateSum, aSmoothing, inverseASmoothing, Sign.exponent, h, Int.sub_eq_add_neg, Int.add_comm]

local instance : Ord Vertex := lexOrd
local instance : Ord Edge := lexOrd

private def orientEdge (e : Edge) : Edge :=
  if compare e.1 e.2 == .gt then (e.2,e.1) else e

private def canonicalEdges (edges : List Edge) : List Edge :=
  BoundedMergeSort.sort (fun a b => compare a b != .gt) edges.length (edges.map orientEdge)

private theorem contains_orientEdge (es : List Edge) (e : Edge) :
    undirected (es.map orientEdge) e ↔ undirected es e := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    change undirected ([orientEdge a] ++ es.map orientEdge) e ↔ undirected ([a] ++ es) e
    rw [undirected_append, undirected_append, ih]
    apply or_congr _ Iff.rfl
    obtain ⟨u,v⟩ := e
    obtain ⟨x,y⟩ := a
    unfold orientEdge
    split <;> simp [undirected, Prod.mk.injEq, and_comm, or_comm]

private theorem undo_canonical (es : List Edge) (e : Edge) :
    undirected (canonicalEdges es) e ↔ undirected es e := by
  have perm := BoundedMergeSort.sort_perm (fun a b : Edge => compare a b != .gt)
    es.length (es.map orientEdge)
  exact (or_congr perm.mem_iff perm.mem_iff).trans (contains_orientEdge es e)

/-- Canonically ordered edge pairs for the coefficients `A` and `A⁻¹`. -/
def Crossing.smoothingSignature (c : Crossing) : List Edge × List Edge :=
  (canonicalEdges (aSmoothing c),canonicalEdges (inverseASmoothing c))

private theorem stateSum_eq_of_signatures (as bs : List Crossing)
    (same : as.map Crossing.smoothingSignature = bs.map Crossing.smoothingSignature)
    (f : List Edge → Int → Int)
    (respect : ∀ a b, (∀ e, undirected a e ↔ undirected b e) → ∀ p, f a p = f b p) :
    stateSum as f = stateSum bs f := by
  induction as generalizing bs f with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at same
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at same
      have aEq := congrArg Prod.fst same.1
      have inverseEq := congrArg Prod.snd same.1
      change canonicalEdges (aSmoothing a) = canonicalEdges (aSmoothing b) at aEq
      change canonicalEdges (inverseASmoothing a) = canonicalEdges (inverseASmoothing b) at inverseEq
      have bind (x y : List Edge) (sig : canonicalEdges x = canonicalEdges y) (shift : Int) :
          (fun es p => f (x ++ es) (p+shift)) = (fun es p => f (y ++ es) (p+shift)) := by
        funext es p
        apply respect
        intro e
        rw [undirected_append, undirected_append, ← undo_canonical x, sig, undo_canonical]
      have step (es : List Edge) (shift : Int) :
          stateSum as (fun tail p => f (es ++ tail) (p+shift)) =
            stateSum bs (fun tail p => f (es ++ tail) (p+shift)) := by
        apply ih _ same.2
        intro x y rel p
        apply respect
        intro e
        rw [undirected_append, undirected_append, rel]
      rw [stateSum_channels, stateSum_channels, step (aSmoothing a) 1, bind _ _ aEq 1]
      simp only [Int.sub_eq_add_neg]
      rw [step (inverseASmoothing a) (-1), bind _ _ inverseEq (-1)]

theorem Diagram.bracket_congr_signatures {a b : Diagram} (nodup : a.vertices.Nodup)
    (vertices : a.vertices.Perm b.vertices)
    (wires : ∀ e, undirected a.wires e ↔ undirected b.wires e)
    (smoothings : a.crossings.map Crossing.smoothingSignature = b.crossings.map Crossing.smoothingSignature) :
    a.bracket = b.bracket := by
  funext e
  unfold Diagram.bracket
  rw [stateSum_eq_of_signatures _ _ smoothings _]
  · congr 1
    funext edges power
    rw [circleCount_congr nodup vertices (fun edge =>
      (undirected_append ..).trans ((or_congr Iff.rfl (wires edge)).trans (undirected_append ..).symm))]
  · intro x y rel p
    rw [circleCount_congr (a := x ++ a.wires) (b := y ++ a.wires)
      nodup (.refl _) (fun edge => by simp only [undirected_append, rel])]

end Jones.PortBracket
