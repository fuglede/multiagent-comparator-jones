import Proofs.BarNatanColoring
import Proofs.DistantSmoothing

/-! Exchange the first two crossing coordinates of a braid word. -/

namespace Jones.Khovanov.BarNatanDistant

open ConcreteCube
open BarNatanColoring (route)

variable {n : Nat} (c d : Crossing n) (w : BraidWord n)

abbrev Before := c :: d :: w
abbrev After := d :: c :: w

/-- Exchange coordinates zero and one and retain the other coordinates. -/
def swapIndex {m : Nat} (i : Fin (m+2)) : Fin (m+2) :=
  ⟨if i.val = 0 then 1 else if i.val = 1 then 0 else i.val,by
    have := i.isLt
    split <;> try omega
    split <;> omega⟩

@[simp] theorem swapIndex_zero (m : Nat) : swapIndex (0 : Fin (m+2)) = 1 := rfl

@[simp] theorem swapIndex_one (m : Nat) : swapIndex (1 : Fin (m+2)) = 0 := rfl

@[simp] theorem swapIndex_tail {m : Nat} (i : Fin m) : swapIndex i.succ.succ = i.succ.succ := by
  apply Fin.ext
  simp [swapIndex, Fin.succ]

@[simp] theorem swapIndex_twice {m : Nat} (i : Fin (m+2)) : swapIndex (swapIndex i) = i := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp

theorem swapIndex_perm (m : Nat) : ((List.finRange (m+2)).map swapIndex).Perm (List.finRange (m+2)) := by
  have nd : ((List.finRange (m+2)).map swapIndex).Nodup := by
    refine List.pairwise_map.mpr ((List.nodup_finRange _).imp ?_)
    intro i j ne eq
    exact ne (by simpa only [swapIndex_twice] using congrArg swapIndex eq)
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
  intro i
  exact ⟨fun _ => List.mem_finRange i,fun _ => List.mem_map.mpr ⟨swapIndex i,List.mem_finRange _,swapIndex_twice i⟩⟩

@[simp] theorem swapCrossing (i : Fin (Before c d w).length) : (After c d w)[(swapIndex i).val] = (Before c d w)[i.val] := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [Before, After]
  · rfl
  · rw [swapIndex_tail]
    rfl

def swapBits {m : Nat} (bits : Fin (m+2) → Bool) : Fin (m+2) → Bool := bits ∘ swapIndex

@[simp] theorem swapBits_twice {m : Nat} (bits : Fin (m+2) → Bool) : swapBits (swapBits bits) = bits := by
  funext i; simp [swapBits]

def firstRoute (bits : Fin (Before c d w).length → Bool) : Routing := route c.sign (bits 0)
def secondRoute (bits : Fin (Before c d w).length → Bool) : Routing := route d.sign (bits 1)
def tailRows (bits : Fin (Before c d w).length → Bool) : ResolvedRows n := rows w (fun i => bits i.succ.succ)

@[simp] theorem tailRows_length (bits : Fin (Before c d w).length → Bool) :
    (tailRows c d w bits).length = w.length := by simp [tailRows, rows]

theorem rows_before (bits : Fin (Before c d w).length → Bool) :
    rows (Before c d w) bits = [(c.index,firstRoute c d w bits),(d.index,secondRoute c d w bits)] ++ tailRows c d w bits := by
  simp only [rows, orientedRows, Before, List.ofFn_succ, List.map_cons]
  rfl

theorem rows_after (bits : Fin (Before c d w).length → Bool) :
    rows (After c d w) (swapBits bits) = [(d.index,secondRoute c d w bits),(c.index,firstRoute c d w bits)] ++ tailRows c d w bits := by
  have reindex : atCrossing (After c d w) (swapBits bits) = atCrossing (Before c d w) bits ∘ swapIndex := by
    funext j
    have crossing : (Before c d w)[(swapIndex j).val] = (After c d w)[j.val] := swapCrossing d c w j
    simp [atCrossing, swapBits, crossing]
  rw [rows, orientedRows, reindex]
  simp only [After, List.ofFn_succ, List.map_cons, Function.comp_apply, swapIndex_zero, swapIndex_tail,
    show (0 : Fin (w.length+1)).succ = (1 : Fin (w.length+2)) from rfl, swapIndex_one]
  rfl

theorem height_swap (bits : Fin (Before c d w).length → Bool) : codeHeight (swapBits bits) = codeHeight bits := by
  simp only [codeHeight, swapBits, List.ofFn_succ, Function.comp_apply, swapIndex_zero, swapIndex_tail,
    show (0 : Fin (w.length+1)).succ = (1 : Fin (w.length+2)) from rfl, swapIndex_one, List.countP_cons]
  omega

theorem quantumShift_swap (h : Nat) : quantumShift (After c d w) h = quantumShift (Before c d w) h := by
  have perm : (After c d w).Perm (Before c d w) := .swap _ _ _
  have signs : negativeCrossings (After c d w) = negativeCrossings (Before c d w) :=
    (perm.filter (fun x : Crossing n => x.sign == Sign.negative)).length_eq
  unfold quantumShift homologicalDegree writhe
  rw [signs]
  simp [After, Before, Int.add_left_comm]

theorem knot_swap (apart : c.index.val+1 < d.index.val) : IsKnot ⟨n, Before c d w⟩ ↔ IsKnot ⟨n, After c d w⟩ := by
  let tail := w.map (fun r => (r.index,Routing.crossed))
  change componentCount ([(c.index,.crossed),(d.index,.crossed)] ++ tail) = 1 ↔
    componentCount ([(d.index,.crossed),(c.index,.crossed)] ++ tail) = 1
  rw [DistantSmoothing.sameCount c.index d.index apart .crossed .crossed tail]

end Jones.Khovanov.BarNatanDistant
