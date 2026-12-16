import ArborescentTopology.BandPushoff

/-!
# The unique crossing of the core and its push-off changes sign
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Ribbon

open Topology unitInterval Patch SumBall Diagram

open Diagram.Flow

def moment (i : Bool) : I :=
  ⟨if i then 9/16 else 7/16,by cases i <;> norm_num⟩

theorem central_interval (i : Bool) (t : I) (h : (direction i t).val.1 = 0) :
    1/4 < (t:ℝ) ∧ (t:ℝ) < 3/4 := by
  change (4*(track i false t).val.1-(track i false t).val.2)/32 = 0 at h
  rw [first_formula] at h
  have a : |1-2*(t:ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [t.prop.2],by linarith [t.prop.1]⟩
  have b := abs_le.mp (le_refl |1-2*(t:ℝ)|)
  cases i <;> simp only [Disk.clip,Disk.side,Bool.false_eq_true,ite_true,ite_false] at h <;>
    split_ifs at h <;> constructor <;> linarith [abs_nonneg (1-2*(t:ℝ))]

theorem straight_piece (i : Bool) (t : I) (a : 1/4 < (t:ℝ)) (b : (t:ℝ) < 3/4) :
    (direction i t).val =
      offset ((2/3:ℝ)*(1-2*t),Disk.side i (1/3:ℝ)) :=
  congrArg offset (congrArg (fun z : Space => z.1) (linear_crossing i t a b).1)

theorem direction_zero (i : Bool) (t : I) :
    (direction i t).val.1 = 0 ↔ t = moment i := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := central_interval i t h
    rw [straight_piece i t a b] at h
    apply Subtype.ext
    cases i <;> norm_num [offset,Disk.side,moment] at h ⊢ <;> linarith
  rintro rfl
  rw [straight_piece _ _ (by cases i <;> norm_num [moment]) (by cases i <;> norm_num [moment])]
  cases i <;> norm_num [offset,Disk.side,moment]

def trace (i : Bool) (s t : I) : Space := ((normal i s t).val,t)

theorem projection (i : Bool) (t u : I) :
    diagram (trace i 0 t) = diagram (trace i 1 u) ↔ t = moment i ∧ u = moment i := by
  change ((normal i 0 t).val.1,(t:ℝ)) = ((normal i 1 u).val.1,(u:ℝ)) ↔ _
  rw [Prod.mk.injEq,normal,normal,contract_one,show (contract 0 (direction i t)).val.1 = 0
    by simp [contract],eq_comm (a := (0:ℝ)),direction_zero,Subtype.val_inj]
  exact ⟨fun ⟨a,b⟩ => ⟨b.trans a,a⟩,fun ⟨a,b⟩ => ⟨b,a.trans b.symm⟩⟩

def chord (i : Bool) (s : I) : Plane :=
  diagram (trace i s nearOut) - diagram (trace i s nearIn)

theorem chords (i : Bool) : chord i 0 = (0,1/4) ∧ chord i 1 = (-1/24,1/4) := by
  have a := straight_piece i nearIn (by norm_num [nearIn]) (by norm_num [nearIn])
  have b := straight_piece i nearOut (by norm_num [nearOut]) (by norm_num [nearOut])
  simp only [chord,trace,diagram,normal,contract_one,a,b]
  norm_num [contract,nearIn,nearOut,offset,Prod.ext_iff]
  ring

def height (i : Bool) (s : I) := (trace i s (moment i)).1.2

theorem above (i : Bool) : height i 0 > height i 1 ↔ i = true := by
  have a := straight_piece i (moment i) (by cases i <;> norm_num [moment])
    (by cases i <;> norm_num [moment])
  simp only [height,trace,normal,contract_one,a]
  cases i <;> norm_num [contract,moment,offset,Disk.side]

def area (i : Bool) :=
  if height i 0 > height i 1 then det2 (chord i 0) (chord i 1)
    else det2 (chord i 1) (chord i 0)

def mixedSign (i : Bool) : ℤ := if 0 < area i then 1 else -1

theorem area_value (i : Bool) : area i = (if i then 1 else -1 : ℝ) / 96 := by
  unfold area
  rw [(chords i).1,(chords i).2]
  simp only [above]
  cases i <;> norm_num [det2]

theorem switch : mixedSign false = -1 ∧ mixedSign true = 1 := by
  norm_num [mixedSign,area_value]

end Jones.Arborescent.Pillow.Geometry.Ribbon
