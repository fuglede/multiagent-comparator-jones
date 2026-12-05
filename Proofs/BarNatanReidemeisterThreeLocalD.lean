import Proofs.BarNatanReidemeisterThreeSuffix
import Proofs.BarNatanReidemeisterThreeDiagonal

/-! The retained idempotent saddle maps are determined by exterior colors. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree.SectorState

open Classical ConcreteCube ComponentGraph ResolutionComponents
open BarNatanColoring (free coloring_iff_rows)
open BarNatan (downFlag setState setState_bits_at setState_bits_other setState_color)
open Pivot (Vector)
open ReidemeisterThreeSmoothing (Side Arrow color_agreement)

variable {n : Nat} {i j : Fin n} {w : BraidWord n} {side other : Side} {a b : Arrow}

/-- Find the source state on a valid local idempotent saddle. -/
def predecessor (u : SectorState i j side w a.target)
    (allowed : downFlag u.val (arrowIndex a) = true) : SectorState i j side w a.source := by
  refine ⟨setState u.val (arrowIndex a) false, ?_⟩
  have eq : (setState u.val (arrowIndex a) false).bits = withPrefix a.source u.suffixBits := by
    funext k
    by_cases changed : k = arrowIndex a
    · subst k
      exact (setState_bits_at _ _ _ (Bool.and_eq_true_iff.mp allowed).2).trans (edge_bits a u.suffixBits).1.symm
    · rw [setState_bits_other _ _ changed, ← u.rebuild]
      exact (edge_other a u.suffixBits k changed).symm
  rw [eq, sectorOf_prefix]

@[simp] theorem predecessor_color (u : SectorState i j side w a.target)
    (allowed : downFlag u.val (arrowIndex a) = true) : (predecessor u allowed).val.color = u.val.color :=
  setState_color _ _ _

@[simp] theorem predecessor_suffixBits (u : SectorState i j side w a.target)
    (allowed : downFlag u.val (arrowIndex a) = true) : (predecessor u allowed).suffixBits = u.suffixBits := by
  funext k
  change (setState u.val (arrowIndex a) false).bits (suffixIndex k) = u.val.bits (suffixIndex k)
  apply setState_bits_other
  intro eq
  have values := congrArg Fin.val eq
  cases a <;> simp [suffixIndex, arrowIndex, Fin.succ] at values

/-- The diagonal differential at the crossing for `a`, between the indicated sectors. -/
def localD (a : Arrow) (v : Vector (SectorState i j side w a.source))
    (u : SectorState i j side w a.target) : Bool :=
  if allowed : downFlag u.val (arrowIndex a) = true then v (predecessor u allowed) else false

private theorem predecessor_of_color {u : SectorState i j side w a.source}
    {v : SectorState i j side w a.target}
    (tail : u.suffixBits = v.suffixBits) (color : u.val.color = v.val.color) :
    ∃ h : downFlag v.val (arrowIndex a) = true, predecessor v h = u := by
  have sourceBit : u.val.bits (arrowIndex a) = false := u.rebuild.symm ▸ (edge_bits a u.suffixBits).1
  have targetBit : v.val.bits (arrowIndex a) = true := v.rebuild.symm ▸ (edge_bits a v.suffixBits).2
  have src := ((coloring_iff_rows _ _ _).mp u.val.colored).2 (arrowIndex a)
  have dst := ((coloring_iff_rows _ _ _).mp v.val.colored).2 (arrowIndex a)
  rw [sourceBit, color] at src
  rw [targetBit] at dst
  have allowed : downFlag v.val (arrowIndex a) = true := by simp [downFlag, free, targetBit, src, dst]
  refine ⟨allowed, Subtype.ext (State.ext_by_bits_color ?_ ((predecessor_color v allowed).trans color.symm))⟩
  rw [← (predecessor v allowed).rebuild, predecessor_suffixBits, ← tail, u.rebuild]

/-- At retained saddles, the source is determined by the target's suffix
and exterior colors. -/
theorem predecessor_exterior (adjacent : i.val+1 = j.val) (untied : a.tie side = none)
    (u : SectorState i j side w a.source) (v : SectorState i j side w a.target) :
    (∃ h : downFlag v.val (arrowIndex a) = true, predecessor v h = u) ↔
      u.suffixBits = v.suffixBits ∧
        ∀ x ∈ closedVertices n (w.length+3), x.1 = 0 ∨ 3 ≤ x.1 → u.val.color x = v.val.color x := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨predecessor_suffixBits v h, fun x _ _ => congrFun (predecessor_color v h) x⟩
  · rintro ⟨tail, exterior⟩
    have colorV := v.colored
    rw [← tail] at colorV
    have test := color_agreement i j adjacent side a (rows w u.suffixBits) u.colored colorV
    have length : (rows w u.suffixBits).length = w.length := by simp [rows]
    rw [length, Nat.add_comm 3 w.length, untied, Option.toList_none] at test
    have color := test.mpr ⟨exterior, fun _ h => False.elim (List.not_mem_nil h)⟩
    apply predecessor_of_color tail
    funext x
    by_cases hx : x ∈ closedVertices n (w.length+3)
    · exact color x hx
    · rw [u.val.padding x hx, v.val.padding x hx]

/-- Matched retained saddles commute with state transport. -/
theorem localD_move (adjacent : i.val+1 = j.val) (untiedA : a.tie side = none)
    (untiedB : b.tie other = none)
    (source : OrdinaryMatch side a.source other b.source)
    (target : OrdinaryMatch side a.target other b.target)
    (v : Vector (SectorState i j other w b.source)) (u : SectorState i j side w a.target) :
    localD a (v ∘ move adjacent source) u = localD b v (move adjacent target u) := by
  let u' := move adjacent target u
  by_cases ha : downFlag u.val (arrowIndex a) = true
  · have exterior := (predecessor_exterior adjacent untiedA (predecessor u ha) u).mp ⟨ha,rfl⟩
    obtain ⟨hb, eq⟩ := (predecessor_exterior adjacent untiedB (move adjacent source (predecessor u ha)) u').mpr
      ⟨by rw [move_suffixBits, move_suffixBits, exterior.1], fun x hx row =>
        (move_exterior adjacent source _ hx row).trans
          ((exterior.2 x hx row).trans (move_exterior adjacent target _ hx row).symm)⟩
    simp [localD, ha, show downFlag (move adjacent target u).val (arrowIndex b) = true from hb]
    exact congrArg v eq.symm
  · have hb : ¬ downFlag u'.val (arrowIndex b) = true := by
      intro h
      let p := predecessor u' h
      have ext := (predecessor_exterior adjacent untiedB p u').mp ⟨h,rfl⟩
      obtain ⟨h',_⟩ := (predecessor_exterior adjacent untiedA (move adjacent source.reverse p) u).mpr
        ⟨by rw [move_suffixBits, ext.1, move_suffixBits], fun x hx row =>
          (move_exterior adjacent source.reverse _ hx row).trans
            ((ext.2 x hx row).trans (move_exterior adjacent target _ hx row))⟩
      exact ha h'
    simp [localD, ha, show ¬ downFlag (move adjacent target u).val (arrowIndex b) = true from hb]

end Jones.Khovanov.BarNatanReidemeisterThree.SectorState
