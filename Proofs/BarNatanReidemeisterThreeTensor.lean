import Proofs.BarNatanReidemeisterThreeMatrix

/-! Factor the global tensor change of basis over the Reidemeister III sectors. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree

open ConcreteCube SectorState
open ReidemeisterThreeSmoothing (Side Sector)
open Pivot (Vector add zero)
open Linearization (sum sum_map_eq sum_congr sum_false sum_perm sum_xor sum_cons sum_nil sum_flatMap)
open BarNatanConjugation (fiber mem_fiber fiber_nodup transform changeCube_eq_transform)
open BarNatanBasisChange (changeCube coefficient changeCube_involutive)
open BarNatanLocalAlgebra (changeBasis)
open Jones.BarNatan.ReidemeisterThree (Chart LinearEquiv Linear Cochains)

variable {n : Nat} {i j : Fin n} {w : BraidWord n} {side other : Side} {s t : Sector}

/-- The fixed-suffix fiber inside a sector. -/
def sectorFiber (u : SectorState i j side w s) : List (SectorState i j side w s) :=
  (fiber (word i j side w) u.val.bits).attach.map fun x =>
    ⟨x.val, (congrArg sectorOf (mem_fiber.mp x.property)).trans u.property⟩

private theorem sectorFiber_vals (u : SectorState i j side w s) :
    (sectorFiber u).map Subtype.val = fiber (word i j side w) u.val.bits := by
  rw [sectorFiber, List.map_map]
  exact (List.attach_map_val (f := id) (l := fiber _ _)).trans (List.map_id _)

private theorem sectorFiber_nodup (u : SectorState i j side w s) : (sectorFiber u).Nodup := by
  have h : ((sectorFiber u).map Subtype.val).Nodup := by
    rw [sectorFiber_vals]
    exact fiber_nodup _
  exact (List.pairwise_map.mp h).imp (fun ne eq => ne (congrArg Subtype.val eq))

private theorem mem_sectorFiber {u v : SectorState i j side w s} :
    v ∈ sectorFiber u ↔ v.suffixBits = u.suffixBits := by
  constructor
  · intro hm
    have h := List.mem_map_of_mem (f := Subtype.val) hm
    rw [sectorFiber_vals] at h
    exact congrArg tailBits (mem_fiber.mp h)
  · intro tail
    have eq : v.val.bits = u.val.bits := by rw [← v.rebuild, ← u.rebuild, tail]
    let m : {z // z ∈ fiber (word i j side w) u.val.bits} := ⟨v.val,mem_fiber.mpr eq⟩
    exact List.mem_map.mpr ⟨m,List.mem_attach _ _,Subtype.ext rfl⟩

/-- The basis-change tensor restricted to one sector. -/
def sectorTensor (v : Vector (SectorState i j side w s)) (u : SectorState i j side w s) : Bool :=
  sum (sectorFiber u) (fun z => v z && coefficient z.val.labels u.val.labels)

theorem tensor_restrict (v : Vector (State (word i j side w))) :
    sectorTensor (v ∘ (Subtype.val : SectorState i j side w s → State (word i j side w))) =
      changeCube v ∘ Subtype.val := by
  funext u
  rw [sectorTensor, changeCube_eq_transform]
  change sum (sectorFiber u) _ = sum (fiber _ u.val.bits) _
  rw [← sectorFiber_vals u, sum_map_eq]
  rfl

private def extendSector (v : Vector (SectorState i j side w s)) : Vector (State (word i j side w)) :=
  fun z => if h : sectorOf z.bits = s then v ⟨z,h⟩ else false

private theorem extendSector_restrict (v : Vector (SectorState i j side w s)) :
    extendSector v ∘ Subtype.val = v := by
  funext z
  exact dite_eq_left z.property

private theorem sectorTensor_twice (v : Vector (SectorState i j side w s)) :
    sectorTensor (sectorTensor v) = v := by
  rw [← extendSector_restrict v, tensor_restrict, tensor_restrict, changeCube_involutive]

private def sectorTensorLinear (i j : Fin n) (side : Side) (w : BraidWord n) (s : Sector) :
    Linear (SectorState i j side w s) (SectorState i j side w s) where
  map := sectorTensor
  map_zero := by
    funext u
    change sum (sectorFiber u) _ = false
    rw [← sum_false (sectorFiber u)]
    exact sum_congr (fun z _ => Bool.false_and (coefficient z.val.labels u.val.labels))
  map_add v z := by
    funext u
    change sum _ _ = (sum _ _ ^^ sum _ _)
    rw [← sum_xor]
    exact sum_congr (fun x _ => Bool.and_xor_distrib_right _ _ _)

variable (adjacent : i.val+1 = j.val)

/-- The tensor commutes with transport between ordinary sectors with the same matching. -/
theorem tensor_move (m : OrdinaryMatch side s other t) (v : Vector (SectorState i j other w t)) :
    sectorTensor (v ∘ move adjacent m) = sectorTensor v ∘ move adjacent m := by
  funext u
  have nodup : ((sectorFiber u).map (move adjacent m)).Nodup := by
    apply List.pairwise_map.mpr
    exact (sectorFiber_nodup u).imp (fun ne eq => ne (by
      have h := congrArg (move adjacent m.reverse) eq
      simpa only [move_reverse] using h))
  have perm : ((sectorFiber u).map (move adjacent m)).Perm (sectorFiber (move adjacent m u)) := by
    apply (List.perm_ext_iff_of_nodup nodup (sectorFiber_nodup _)).mpr
    intro z
    constructor
    · rintro member
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp member
      apply mem_sectorFiber.mpr
      simpa only [move_suffixBits] using mem_sectorFiber.mp hx
    · intro hz
      have eq := mem_sectorFiber.mp hz
      apply List.mem_map.mpr
      exact ⟨move adjacent m.reverse z,
        mem_sectorFiber.mpr (by simpa only [move_suffixBits] using eq),
        move_reverse adjacent m.reverse z⟩
  change sum (sectorFiber u) _ = sum (sectorFiber (move adjacent m u)) _
  rw [← sum_perm perm, sum_map_eq]
  apply sum_congr
  intro z hz
  exact congrArg (fun c => v (move adjacent m z) && c)
    (move_coefficient adjacent m (mem_sectorFiber.mp hz)).symm

variable (side : Side)

private noncomputable def circleStates (u : SectorState i j side w .first) : List (SectorState i j side w .outer) :=
  [withCircle adjacent side u false, withCircle adjacent side u true]

private theorem circleStates_nodup (u : SectorState i j side w .first) :
    (circleStates adjacent side u).Nodup := by
  have ne : withCircle adjacent side u false ≠ withCircle adjacent side u true := by
    intro eq
    have h := congrArg (circleLabel side) eq
    simp at h
  simp [circleStates, ne]

private theorem circleStates_forget {u : SectorState i j side w .first} {z : SectorState i j side w .outer}
    (h : z ∈ circleStates adjacent side u) : withoutCircle adjacent side z = u := by
  simp only [circleStates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp

private theorem circleFiber_perm (u : SectorState i j side w .first) (label : Bool) :
    ((sectorFiber u).flatMap (circleStates adjacent side)).Perm
      (sectorFiber (withCircle adjacent side u label)) := by
  have nodup : ((sectorFiber u).flatMap (circleStates adjacent side)).Nodup := by
    rw [List.Nodup, List.pairwise_flatMap]
    refine ⟨fun z _ => circleStates_nodup adjacent side z, (sectorFiber_nodup u).imp ?_⟩
    intro v z ne a ha b hb eq
    exact ne ((circleStates_forget adjacent side ha).symm.trans
      ((congrArg (withoutCircle adjacent side) eq).trans (circleStates_forget adjacent side hb)))
  apply (List.perm_ext_iff_of_nodup nodup (sectorFiber_nodup _)).mpr
  intro x
  rw [List.mem_flatMap, mem_sectorFiber, withCircle_suffixBits]
  constructor
  · rintro ⟨z,hz,hx⟩
    have tail := congrArg suffixBits (circleStates_forget adjacent side hx)
    exact (by simpa only [withoutCircle_suffixBits] using tail.trans (mem_sectorFiber.mp hz))
  · intro hx
    refine ⟨withoutCircle adjacent side x, mem_sectorFiber.mpr (by simpa only [withoutCircle_suffixBits] using hx), ?_⟩
    have eq := (with_withoutCircle adjacent side x).symm
    simp only [circleStates, List.mem_cons, List.not_mem_nil, or_false]
    cases labelX : circleLabel side x
    · exact .inl (by simpa only [labelX] using eq)
    · exact .inr (by simpa only [labelX] using eq)

private theorem combine_circle_tensor (f t c label : Bool) :
    ((f && (c && changeBasis false label)) ^^ (t && (c && changeBasis true label))) =
      ((if label then f ^^ t else f) && c) := by decide +revert

/-- The tensor at the outer sector factors through the label of its extra circle. -/
theorem tensor_circle (v : Vector (SectorState i j side w .outer)) (label : Bool)
    (u : SectorState i j side w .first) :
    sectorTensor v (withCircle adjacent side u label) =
      sectorTensor (fun z => if label then v (withCircle adjacent side z false) ^^
        v (withCircle adjacent side z true) else v (withCircle adjacent side z false)) u := by
  rw [sectorTensor, ← sum_perm (circleFiber_perm adjacent side u label), sum_flatMap, sectorTensor]
  apply sum_congr
  intro z hz
  have tail := mem_sectorFiber.mp hz
  simp only [circleStates, sum_cons, sum_nil, Bool.xor_false,
    withCircle_coefficient adjacent side tail]
  exact combine_circle_tensor _ _ _ _

private def sectorTensorEquiv (i j : Fin n) (w : BraidWord n) (s : Sector) :
    LinearEquiv (SectorState i j side w s) (SectorState i j side w s) :=
  ⟨sectorTensorLinear i j side w s, sectorTensorLinear i j side w s, sectorTensor_twice, sectorTensor_twice⟩

/-- Change basis on the five ordinary label types in the matrix. -/
def tensorChart (i j : Fin n) (w : BraidWord n) : Chart
    (SectorState i j side w .none) (SectorState i j side w .first) (SectorState i j side w .middle)
      (SectorState i j side w .firstMiddle) (SectorState i j side w .middleLast)
    (SectorState i j side w .none) (SectorState i j side w .first) (SectorState i j side w .middle)
      (SectorState i j side w .firstMiddle) (SectorState i j side w .middleLast) where
  origin := sectorTensorEquiv side i j w .none
  first := sectorTensorEquiv side i j w .first
  middle := sectorTensorEquiv side i j w .middle
  firstMiddle := sectorTensorEquiv side i j w .firstMiddle
  middleLast := sectorTensorEquiv side i j w .middleLast

/-- In sector coordinates, the global tensor acts independently on the five
ordinary label types once the extra circle has been changed. -/
theorem read_changeCube (v : Vector (State (word i j side w))) :
    readMonomial adjacent side (changeCube v) = (tensorChart side i j w).map (readDiagonal adjacent side v) := by
  apply Cochains.ext <;> simp only [readMonomial, readDiagonal, Chart.map, tensorChart,
    sectorTensorEquiv, sectorTensorLinear]
  · exact (tensor_restrict (i := i) (j := j) (w := w) (side := side) (s := .none) v).symm
  · exact (tensor_restrict (i := i) (j := j) (w := w) (side := side) (s := .first) v).symm
  · exact (tensor_restrict (i := i) (j := j) (w := w) (side := side) (s := .middle) v).symm
  · funext u
    exact (congrFun (tensor_restrict (i := i) (j := j) (w := w) (side := side) (s := .last) v) (move adjacent (firstLastMatch side) u)).symm.trans
      (congrFun (tensor_move adjacent (firstLastMatch side) (v ∘ Subtype.val)) u).symm
  · exact (tensor_restrict (i := i) (j := j) (w := w) (side := side) (s := .firstMiddle) v).symm
  · funext u
    exact (congrFun (tensor_restrict (i := i) (j := j) (w := w) (side := side) (s := .outer) v) (withCircle adjacent side u true)).symm.trans
      (tensor_circle adjacent side (v ∘ Subtype.val) true u)
  · funext u
    exact (congrFun (tensor_restrict (i := i) (j := j) (w := w) (side := side) (s := .outer) v) (withCircle adjacent side u false)).symm.trans
      (tensor_circle adjacent side (v ∘ Subtype.val) false u)
  · exact (tensor_restrict (i := i) (j := j) (w := w) (side := side) (s := .middleLast) v).symm
  · funext u
    exact (congrFun (tensor_restrict (i := i) (j := j) (w := w) (side := side) (s := .all) v) (move adjacent (firstAllMatch side) u)).symm.trans
      (congrFun (tensor_move adjacent (firstAllMatch side) (v ∘ Subtype.val)) u).symm

private theorem tensor_move_coefficients (m : OrdinaryMatch side s other t) :
    (sectorTensorEquiv side i j w s).comp (moveCoefficients i j adjacent w m) =
      (moveCoefficients i j adjacent w m).comp (sectorTensorEquiv other i j w t) := by
  apply LinearEquiv.ext
  · apply Linear.ext
    funext v
    simp only [LinearEquiv.comp, Function.comp_apply, moveCoefficients_forward, sectorTensorEquiv,
      sectorTensorLinear]
    exact (tensor_move (i := i) (j := j) (w := w) (side := other) (other := side) (s := t) (t := s)
      adjacent m.reverse v).symm
  · apply Linear.ext
    funext v
    simp only [LinearEquiv.comp, Function.comp_apply, moveCoefficients_backward, sectorTensorEquiv,
      sectorTensorLinear]
    exact tensor_move (i := i) (j := j) (w := w) (side := side) (other := other) (s := s) (t := t)
      adjacent m v

/-- The basis changes on ordinary labels commute with the reindexing between the two sides. -/
theorem tensor_swap :
    (tensorChart .bab i j w).comp (swapChart i j adjacent w) =
      (swapChart i j adjacent w).comp (tensorChart .aba i j w).flip := by
  apply Chart.ext <;> simp only [tensorChart, swapChart, Chart.comp, Chart.flip]
  · exact tensor_move_coefficients adjacent .bab (other := .aba) (s := .none) (t := .none) ⟨rfl,rfl,rfl⟩
  · exact tensor_move_coefficients adjacent .bab (other := .aba) (s := .first) (t := .middle) ⟨rfl,rfl,rfl⟩
  · exact tensor_move_coefficients adjacent .bab (other := .aba) (s := .middle) (t := .first) ⟨rfl,rfl,rfl⟩
  · exact tensor_move_coefficients adjacent .bab (other := .aba) (s := .firstMiddle) (t := .middleLast) ⟨rfl,rfl,rfl⟩
  · exact tensor_move_coefficients adjacent .bab (other := .aba) (s := .middleLast) (t := .firstMiddle) ⟨rfl,rfl,rfl⟩

end Jones.Khovanov.BarNatanReidemeisterThree
