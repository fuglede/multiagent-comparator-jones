import Proofs.FourStrandExponentConic

/-!
# The area equation with three longer squared runs

Four exponents are held fixed. The alternating difference eliminates
one of the three remaining exponents. The ordered pair area then has
one of two binary normal forms, with an explicit integral change of
coordinates.
-/

namespace Jones.TL₄.FoldKernelTransfer

private abbrev Shape := Fin 7 → Int

private theorem fin_seven (i : Fin 7) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  have range := i.isLt
  have values : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases values with eq | eq | eq | eq | eq | eq | eq
  · exact Or.inl (Fin.ext eq)
  · exact Or.inr (Or.inl (Fin.ext eq))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext eq)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext eq))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext eq)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext eq))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext eq))))))

private def balance (w : Shape) : Int := w 0-w 1+w 2-w 3+w 4-w 5+w 6

private def area (w : Shape) : Int := w 0*w 1+(w 0+w 2)*w 3+(w 0+w 2+w 4)*w 5

private def positionSign (i : Fin 7) : Int := if i=1 ∨ i=3 ∨ i=5 then -1 else 1

private def replace (w : Shape) (i : Fin 7) (x : Int) : Shape := fun k => if k=i then x else w k

private theorem balance_replace (w : Shape) (i : Fin 7) (x : Int) :
    balance (replace w i x) = balance w + positionSign i * (x-w i) := by
  rcases fin_seven i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [balance,replace,positionSign] <;> omega

private def slope (i j : Fin 7) : Int := -(positionSign j*positionSign i)

private theorem slope_sign (i j : Fin 7) : slope i j=1 ∨ slope i j= -1 := by
  unfold slope positionSign
  split <;> split <;> decide

private def quadratic (i j : Fin 7) : Int := if positionSign i=1 ∧ positionSign j= -1 then 1 else 0


private def offsetThree (i j k : Fin 7) (p : Shape) (z : Int) : Int :=
  positionSign k*(z-balance (replace (replace (replace p i 0) j 0) k 0))

private def fillThree (i j k : Fin 7) (p : Shape) (z x y : Int) : Shape :=
  replace (replace (replace p i x) j y) k (slope i k*x+slope j k*y+offsetThree i j k p z)

private def leadingThree (i j k : Fin 7) (x y : Int) : Int :=
  quadratic i j*x*y + quadratic i k*x*(slope i k*x+slope j k*y) +
    quadratic j k*y*(slope i k*x+slope j k*y)

private theorem area_fillThree (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (p : Shape) (z x y : Int) :
    let C := area (fillThree i j k p z 0 0)
    let B₁ := area (fillThree i j k p z 1 0)-C-leadingThree i j k 1 0
    let B₂ := area (fillThree i j k p z 0 1)-C-leadingThree i j k 0 1
    area (fillThree i j k p z x y) = leadingThree i j k x y+B₁*x+B₂*y+C := by
  rcases fin_seven i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin_seven j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin_seven k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (exfalso; exact (by decide : ¬ _) ij) | (exfalso; exact (by decide : ¬ _) jk) |
    (simp [quadratic,fillThree,leadingThree,area,replace,slope,positionSign] <;> grind only)

private theorem positionSign_cases (i : Fin 7) : positionSign i = 1 ∨ positionSign i = -1 := by
  unfold positionSign
  split <;> decide

private theorem fillThree_recovers (w : Shape) (i j k : Fin 7) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    fillThree i j k w (balance w) (w i) (w j) = w := by
  have j_i := Ne.symm ij
  have k_i := Ne.symm ik
  have k_j := Ne.symm jk
  have last : slope i k*w i+slope j k*w j+offsetThree i j k w (balance w)=w k := by
    simp [offsetThree,balance_replace,replace,slope,positionSign,j_i,k_i,k_j]
    split <;> split <;> split <;> grind only
  rw [fillThree,last]
  funext h
  by_cases hk : h=k
  · simp [replace,hk]
  · by_cases hj : h=j
    · simp [replace,hj,jk]
    · by_cases hi : h=i
      · simp [replace,hi,ik,ij]
      · simp [replace,hk,hj,hi]

private theorem linearThree_nonconstant (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (p : Shape) (z : Int) (nonzero : ∀ h, h≠i → h≠j → h≠k → p h≠0)
    (qx : leadingThree i j k 1 0 = 0) (qy : leadingThree i j k 0 1 = 0)
    (qxy : leadingThree i j k 1 1 = 0) :
    let C := area (fillThree i j k p z 0 0)
    area (fillThree i j k p z 1 0) ≠ C ∨ area (fillThree i j k p z 0 1) ≠ C := by
  have n₀ := nonzero 0
  have n₁ := nonzero 1
  have n₂ := nonzero 2
  have n₃ := nonzero 3
  have n₄ := nonzero 4
  have n₅ := nonzero 5
  have n₆ := nonzero 6
  clear nonzero
  rcases fin_seven i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin_seven j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin_seven k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (exfalso; exact (by decide : ¬ _) ij) | (exfalso; exact (by decide : ¬ _) jk) |
    (simp [leadingThree,quadratic,slope,positionSign] at qx qy qxy)
  all_goals
    simp [offsetThree,fillThree,area,balance,replace,slope,positionSign] at n₀ n₁ n₂ n₃ n₄ n₅ n₆ ⊢ <;>
      grind only

/-- The integral change from the original pair of free exponents to the
pair used in the normal form. -/
private inductive ThreeLongCoordinates where
  | unchanged | sumFirst | differenceSecond

private def ThreeLongCoordinates.encode (changeOfBasis : ThreeLongCoordinates) (x y : Int) : Int × Int :=
  match changeOfBasis with
  | .unchanged => (x,y)
  | .sumFirst => (x+y,y)
  | .differenceSecond => (y,y-x)

private def ThreeLongCoordinates.first : ThreeLongCoordinates → ExponentAffineForm
  | .unchanged => ⟨1,0,0⟩
  | .sumFirst | .differenceSecond => ⟨1,-1,0⟩

private def ThreeLongCoordinates.second : ThreeLongCoordinates → ExponentAffineForm
  | .unchanged | .sumFirst => ⟨0,1,0⟩
  | .differenceSecond => ⟨1,0,0⟩

private theorem ThreeLongCoordinates.first_encode (changeOfBasis : ThreeLongCoordinates) (x y : Int) :
    let uv := changeOfBasis.encode x y
    changeOfBasis.first.eval uv.1 uv.2 = x := by
  cases changeOfBasis <;> simp [encode,first,ExponentAffineForm.eval] <;> omega

private theorem ThreeLongCoordinates.second_encode (changeOfBasis : ThreeLongCoordinates) (x y : Int) :
    let uv := changeOfBasis.encode x y
    changeOfBasis.second.eval uv.1 uv.2 = y := by
  cases changeOfBasis <;> simp [encode,second,ExponentAffineForm.eval]

private def normalForm (i j k : Fin 7) (p : Shape) (z : Int) : ExponentConic × ThreeLongCoordinates :=
  let C := area (fillThree i j k p z 0 0)
  let B₁ := area (fillThree i j k p z 1 0)-C-leadingThree i j k 1 0
  let B₂ := area (fillThree i j k p z 0 1)-C-leadingThree i j k 0 1
  if positionSign i=1 then
    if positionSign j=1 then
      if positionSign k= -1 then (.rankOne true B₁ (B₂-B₁) C,.sumFirst)
      else (.rankOne false B₁ B₂ C,.unchanged)
    else
      if positionSign k= -1 then (.rankOne true B₁ B₂ C,.unchanged)
      else (.split B₁ B₂ C,.unchanged)
  else
    if positionSign j=1 ∧ positionSign k= -1 then (.split (B₁+B₂) (-B₁) C,.differenceSecond)
    else (.rankOne false B₁ B₂ C,.unchanged)

private theorem normalForm_eval (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (p : Shape) (z x y : Int) :
    let form := normalForm i j k p z
    let uv := form.2.encode x y
    form.1.eval uv.1 uv.2 = area (fillThree i j k p z x y) := by
  have expansion := area_fillThree i j k ij jk p z x y
  dsimp only at expansion ⊢
  rw [expansion]
  rcases positionSign_cases i with si | si <;>
    rcases positionSign_cases j with sj | sj <;>
    rcases positionSign_cases k with sk | sk <;>
    simp [normalForm,ThreeLongCoordinates.encode,ExponentConic.eval,leadingThree,quadratic,slope,si,sj,sk] <;>
    grind only

private theorem normalForm_nonconstant (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (p : Shape) (z : Int) (nonzero : ∀ h, h≠i → h≠j → h≠k → p h≠0) :
    (normalForm i j k p z).1.nonconstant := by
  rcases positionSign_cases i with si | si <;>
    rcases positionSign_cases j with sj | sj <;>
    rcases positionSign_cases k with sk | sk <;>
    simp [normalForm,ExponentConic.nonconstant,leadingThree,quadratic,slope,si,sj,sk]
  all_goals
    have bound := linearThree_nonconstant i j k ij jk p z nonzero
      (by simp [leadingThree,quadratic,slope,si,sj,sk])
      (by simp [leadingThree,quadratic,slope,si,sj,sk])
      (by simp [leadingThree,quadratic,slope,si,sj,sk])
    dsimp only at bound
    rcases bound with first | second <;> omega

private def thirdForm (p q : ExponentAffineForm) (s t b : Int) : ExponentAffineForm :=
  ⟨s*p.first+t*q.first,s*p.second+t*q.second,s*p.constant+t*q.constant+b⟩

private theorem thirdForm_eval (p q : ExponentAffineForm) (s t b u v : Int) :
    (thirdForm p q s t b).eval u v=s*p.eval u v+t*q.eval u v+b := by
  unfold thirdForm ExponentAffineForm.eval
  grind only

private def exponentForms (coord : ThreeLongCoordinates) (i j k : Fin 7) (p : Shape) (z : Int) (h : Fin 7) :
    ExponentAffineForm :=
  if h=k then thirdForm coord.first coord.second (slope i k) (slope j k) (offsetThree i j k p z)
  else if h=j then coord.second
  else if h=i then coord.first
  else ⟨0,0,p h⟩

private theorem exponentForms_eval (coord : ThreeLongCoordinates) (i j k h : Fin 7) (p : Shape) (z x y : Int) :
    let uv := coord.encode x y
    (exponentForms coord i j k p z h).eval uv.1 uv.2 = fillThree i j k p z x y h := by
  dsimp only
  rw [exponentForms,fillThree]
  by_cases hk : h=k
  · simp only [hk,ite_true,replace,thirdForm_eval,coord.first_encode,coord.second_encode]
  · by_cases hj : h=j
    · have jk : j≠k := fun eq => hk (hj.trans eq)
      simp only [replace,hj,jk,ite_false,ite_true,coord.second_encode]
    · by_cases hi : h=i
      · have ik : i≠k := fun eq => hk (hi.trans eq)
        have ij : i≠j := fun eq => hj (hi.trans eq)
        simp only [replace,hi,ik,ij,ite_false,ite_true,coord.first_encode]
      · simp [replace,hk,hj,hi,ExponentAffineForm.eval]

private def integralSample (f : ExponentCurve) (forms : Fin 7 → ExponentAffineForm) (t : Int) : Option Shape :=
  if f.first.eval t%f.denominator=0 ∧ f.second.eval t%f.denominator=0 then
    some fun h => (forms h).eval (f.first.eval t/f.denominator) (f.second.eval t/f.denominator)
  else none

private def curveSamples (f : ExponentCurve) (forms : Fin 7 → ExponentAffineForm) : List Shape :=
  let B := (f.parameterBound (List.ofFn forms)).toNat
  ((List.range (2*B+1)).map fun n : Nat => (n:Int)-B).filterMap (integralSample f forms)

/-- Finite representatives for the three chosen run positions and the
four fixed signed exponents, with the given alternating difference. -/
def sevenSquaredThreeSamples (i j k : Fin 7) (p : Fin 7 → Int) (z : Int) : List (Fin 7 → Int) :=
  let frame := normalForm i j k p z
  frame.1.curves.flatMap fun f => curveSamples f (exponentForms frame.2 i j k p z)

private theorem sample_of_represents {f : ExponentCurve} {forms : Fin 7 → ExponentAffineForm} {t u v : Int}
    (positive : 0 < f.denominator) (rep : f.Represents t u v) :
    integralSample f forms t = some (fun h => (forms h).eval u v) := by
  unfold integralSample
  rw [rep.1,rep.2]
  have dn : f.denominator ≠ 0 := by omega
  simp [Int.mul_ediv_cancel_left _ dn]

private theorem sample_mem_curve {f : ExponentCurve} {forms : Fin 7 → ExponentAffineForm} {t u v : Int}
    (positive : 0 < f.denominator) (lo : -(f.parameterBound (List.ofFn forms)) ≤ t)
    (hi : t ≤ f.parameterBound (List.ofFn forms)) (rep : f.Represents t u v) :
    (fun h => (forms h).eval u v) ∈ curveSamples f forms := by
  apply List.mem_filterMap.mpr
  refine ⟨t,?_,sample_of_represents positive rep⟩
  apply List.mem_map.mpr
  let B := f.parameterBound (List.ofFn forms)
  have nonneg : 0 ≤ B := by omega
  refine ⟨(t+B).toNat,List.mem_range.mpr (by omega),?_⟩
  omega

private theorem samples_cover_fill (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (p : Shape) (z x y : Int) (nonzero : ∀ h, h≠i → h≠j → h≠k → p h≠0)
    (zero : area (fillThree i j k p z x y)=0) :
    ∃ r ∈ sevenSquaredThreeSamples i j k p z, ∀ h,
      (fillThree i j k p z x y h)%16=r h%16 ∧
        capSquaredExponent 3 (fillThree i j k p z x y h)=capSquaredExponent 3 (r h) := by
  let frame := normalForm i j k p z
  let uv := frame.2.encode x y
  let forms := exponentForms frame.2 i j k p z
  have live := normalForm_nonconstant i j k ij jk p z nonzero
  have zeros : frame.1.eval uv.1 uv.2=0 := (normalForm_eval i j k ij jk p z x y).trans zero
  obtain ⟨f,mem,_,t,u',v',lo,hi,_,positive,_,rep,equal⟩ :=
    frame.1.exists_bounded_representative (List.ofFn forms) live zeros
  let r : Shape := fun h => (forms h).eval u' v'
  have hr : r ∈ curveSamples f forms := sample_mem_curve positive lo hi rep
  refine ⟨r,List.mem_flatMap.mpr ⟨f,mem,hr⟩,?_⟩
  intro h
  have found := equal (forms h) (List.mem_ofFn.mpr ⟨h,rfl⟩)
  rw [show (forms h).eval uv.1 uv.2 = fillThree i j k p z x y h from
    exponentForms_eval frame.2 i j k h p z x y] at found
  exact found

/-- The four fixed exponents, with the three chosen positions set to zero. -/
def sevenSquaredThreeTemplate (i j k : Fin 7) (w : Fin 7 → Int) : Fin 7 → Int :=
  replace (replace (replace w i 0) j 0) k 0

private theorem fillThree_template (i j k : Fin 7) (w : Shape) (z x y : Int) :
    fillThree i j k (sevenSquaredThreeTemplate i j k w) z x y = fillThree i j k w z x y := by
  have fixed : sevenSquaredThreeTemplate i j k (sevenSquaredThreeTemplate i j k w) = sevenSquaredThreeTemplate i j k w := by
    funext h
    by_cases hk : h=k <;> by_cases hj : h=j <;> by_cases hi : h=i <;>
      simp only [sevenSquaredThreeTemplate,replace,hk,hj,hi,ite_true,ite_false]
  have value : offsetThree i j k (sevenSquaredThreeTemplate i j k w) z=offsetThree i j k w z := by
    change positionSign k*(z-balance (sevenSquaredThreeTemplate i j k (sevenSquaredThreeTemplate i j k w))) =
      positionSign k*(z-balance (sevenSquaredThreeTemplate i j k w))
    rw [fixed]
  unfold fillThree
  rw [value]
  funext h
  by_cases hk : h=k <;> by_cases hj : h=j <;> by_cases hi : h=i <;>
    simp only [sevenSquaredThreeTemplate,replace,hk,hj,hi,ite_true,ite_false]

/-- Zero ordered-pair area gives a finite representative with the same
trace residues and capped exponents. The other four exponents are fixed. -/
theorem sevenSquaredThreeSamples_cover (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (w : Fin 7 → Int) (nonzero : ∀ h, w h ≠ 0)
    (zero : w 0*w 1+(w 0+w 2)*w 3+(w 0+w 2+w 4)*w 5=0) :
    ∃ r ∈ sevenSquaredThreeSamples i j k (sevenSquaredThreeTemplate i j k w)
        (w 0-w 1+w 2-w 3+w 4-w 5+w 6),
      ∀ h, w h%16=r h%16 ∧ capSquaredExponent 3 (w h)=capSquaredExponent 3 (r h) := by
  have di : i≠j := by intro eq; rw [eq] at ij; omega
  have dk : i≠k := by intro eq; rw [eq] at ij; omega
  have dj : j≠k := by intro eq; rw [eq] at jk; omega
  let p := sevenSquaredThreeTemplate i j k w
  have shortNonzero (h : Fin 7) (hi : h≠i) (hj : h≠j) (hk : h≠k) : p h≠0 := by
    simpa [p,sevenSquaredThreeTemplate,replace,hi,hj,hk] using nonzero h
  have reconstruct : fillThree i j k p (balance w) (w i) (w j)=w := by
    rw [fillThree_template,fillThree_recovers w i j k di dk dj]
  have areaZero : area (fillThree i j k p (balance w) (w i) (w j))=0 := by rwa [reconstruct]
  obtain ⟨r,mem,matchings⟩ := samples_cover_fill i j k ij jk p (balance w) (w i) (w j) shortNonzero areaZero
  rw [reconstruct] at matchings
  exact ⟨r,mem,matchings⟩

/-- The signed square exponents of seven runs in their given order. -/
def sevenSquaredSignedExponents (a b c d e f g : KernelRun) (h : Fin 7) : Int :=
  match h.val with
  | 0 => a.signedCopies
  | 1 => b.signedCopies
  | 2 => c.signedCopies
  | 3 => d.signedCopies
  | 4 => e.signedCopies
  | 5 => f.signedCopies
  | _ => g.signedCopies

/-- Unit Jones for a first-to-first seed gives a finite representative
from one of the two allowed differences. The representative retains the
trace residues and the capped exponents. -/
theorem sevenSquaredThreeSamples_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let w := sevenSquaredSignedExponents a b c d e f g
    ∃ z ∈ ([0,1] : List Int), ∃ r ∈ sevenSquaredThreeSamples i j k (sevenSquaredThreeTemplate i j k w) z,
      sevenSquaredNecessaryTests r = true ∧
        ∀ h, w h%16=r h%16 ∧ capSquaredExponent 3 (w h)=capSquaredExponent 3 (r h) := by
  obtain ⟨zero,difference⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  let w := sevenSquaredSignedExponents a b c d e f g
  have signedNonzero (h : Fin 7) : w h≠0 := by
    rcases fin_seven h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a.signedCopies_ne_zero (positive _ (by simp))
    · exact b.signedCopies_ne_zero (positive _ (by simp))
    · exact c.signedCopies_ne_zero (positive _ (by simp))
    · exact d.signedCopies_ne_zero (positive _ (by simp))
    · exact e.signedCopies_ne_zero (positive _ (by simp))
    · exact f.signedCopies_ne_zero (positive _ (by simp))
    · exact g.signedCopies_ne_zero (positive _ (by simp))
  have diff : balance w=0 ∨ balance w=1 := by
    change a.signedCopies-b.signedCopies+c.signedCopies-d.signedCopies+e.signedCopies-f.signedCopies+g.signedCopies=0 ∨
      a.signedCopies-b.signedCopies+c.signedCopies-d.signedCopies+e.signedCopies-f.signedCopies+g.signedCopies=1
    omega
  obtain ⟨r,mem,preserved⟩ := sevenSquaredThreeSamples_cover i j k ij jk w signedNonzero zero
  refine ⟨balance w,by simpa using diff,r,mem,?_,preserved⟩
  rw [← sevenSquaredNecessaryTests_congr (fun h => (preserved h).1) (fun h => (preserved h).2)]
  exact sevenSquaredNecessaryTests_of_unitJones v a b c d e f g w rfl ha hb hc hd he hf hg positive factor unit

/-- Exponents for a template with the three chosen positions left free. -/
def sevenSquaredThreeChoices (i j k h : Fin 7) : List Int :=
  if h=i ∨ h=j ∨ h=k then [0] else [-2,-1,1,2]

private def threeLongAt (i j k : Fin 7) (w : Fin 7 → Int) : Bool :=
  2 < (w i).natAbs && 2 < (w j).natAbs && 2 < (w k).natAbs

/-- Finite representatives passing the necessary tests. All four fixed
exponents are nonzero and have magnitude at most two. -/
def sevenSquaredThreeCandidates (i j k : Fin 7) : List (Fin 7 → Int) :=
  (sevenSquaredExponentTemplates (sevenSquaredThreeChoices i j k)).flatMap fun p =>
    ([0,1] : List Int).flatMap fun z =>
      (sevenSquaredThreeSamples i j k p z).filter fun r =>
        threeLongAt i j k r && sevenSquaredNecessaryTests r

private theorem shortExponent_mem {x : Int} (nonzero : x≠0) (short : x.natAbs ≤ 2) :
    x ∈ ([-2,-1,1,2] : List Int) := by
  have range : x= -2 ∨ x= -1 ∨ x=1 ∨ x=2 := by omega
  simpa using range

/-- The original short exponents give a template in the finite list. -/
theorem sevenSquaredThreeTemplate_mem (i j k : Fin 7) (w : Fin 7 → Int)
    (nonzero : ∀ h, w h ≠ 0) (short : ∀ h, h≠i → h≠j → h≠k → (w h).natAbs ≤ 2) :
    sevenSquaredThreeTemplate i j k w ∈ sevenSquaredExponentTemplates (sevenSquaredThreeChoices i j k) := by
  apply mem_sevenSquaredExponentTemplates
  intro h
  by_cases hk : h=k
  · simp [sevenSquaredThreeTemplate,sevenSquaredThreeChoices,replace,hk]
  · by_cases hj : h=j
    · have jk : j≠k := fun eq => hk (hj.trans eq)
      simp [sevenSquaredThreeTemplate,sevenSquaredThreeChoices,replace,hj,jk]
    · by_cases hi : h=i
      · have ik : i≠k := fun eq => hk (hi.trans eq)
        have ij : i≠j := fun eq => hj (hi.trans eq)
        simp [sevenSquaredThreeTemplate,sevenSquaredThreeChoices,replace,hi,ik,ij]
      · simpa [sevenSquaredThreeTemplate,sevenSquaredThreeChoices,replace,hi,hj,hk] using
          shortExponent_mem (nonzero h) (short h hi hj hk)

/-- A unit-Jones seed with longer runs at `i`, `j`, and `k` and four
short runs has a candidate in the finite list. -/
theorem sevenSquaredThreeCandidates_nonempty_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (short : ∀ h, h≠i → h≠j → h≠k → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let w := sevenSquaredSignedExponents a b c d e f g
    ∃ r ∈ sevenSquaredThreeCandidates i j k,
      ∀ h, w h%16=r h%16 ∧ capSquaredExponent 3 (w h)=capSquaredExponent 3 (r h) := by
  obtain ⟨z,hz,r,mem,accepted,preserved⟩ :=
    sevenSquaredThreeSamples_of_unitJones v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk factor unit
  let w := sevenSquaredSignedExponents a b c d e f g
  have nonzero (h : Fin 7) : w h ≠ 0 := by
    rcases fin_seven h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a.signedCopies_ne_zero (positive _ (by simp))
    · exact b.signedCopies_ne_zero (positive _ (by simp))
    · exact c.signedCopies_ne_zero (positive _ (by simp))
    · exact d.signedCopies_ne_zero (positive _ (by simp))
    · exact e.signedCopies_ne_zero (positive _ (by simp))
    · exact f.signedCopies_ne_zero (positive _ (by simp))
    · exact g.signedCopies_ne_zero (positive _ (by simp))
  have p_mem := sevenSquaredThreeTemplate_mem i j k w nonzero short
  have capLong (h : Fin 7) : 2 < (w h).natAbs ↔ 2 < (r h).natAbs := by
    rw [longSquaredExponent_iff_cap (w h),longSquaredExponent_iff_cap (r h),(preserved h).2]
  have lr : threeLongAt i j k r = true := by
    simp only [threeLongAt,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨(capLong i).mp long.1,(capLong j).mp long.2.1⟩,(capLong k).mp long.2.2⟩
  exact ⟨r,List.mem_flatMap.mpr ⟨_,p_mem,List.mem_flatMap.mpr ⟨z,hz,
    List.mem_filter.mpr ⟨mem,by simp [lr,accepted]⟩⟩⟩,preserved⟩

/-- The parameterizations of the area equation for this short template. -/
def sevenSquaredThreeCurves (i j k : Fin 7) (p : Fin 7 → Int) (z : Int) : List ExponentCurve :=
  (normalForm i j k p z).1.curves

/-- Every curve in the finite seven-run checker has denominator one. -/
theorem sevenSquaredThreeCurves_denominator (i j k : Fin 7) (p : Fin 7 → Int) (z : Int)
    (f : ExponentCurve) (mem : f ∈ sevenSquaredThreeCurves i j k p z) : f.denominator = 1 :=
  ExponentConic.curves_denominator mem

/-- The numerator for an original signed exponent along an area curve. -/
def sevenSquaredThreeNumerator (i j k : Fin 7) (p : Fin 7 → Int) (z : Int)
    (f : ExponentCurve) (h : Fin 7) : ExponentQuadratic :=
  (exponentForms (normalForm i j k p z).2 i j k p z h).numerator f

/-- Fixing both free coordinates fixes all seven exponent numerators. -/
theorem sevenSquaredThreeNumerator_eval_congr (i j k : Fin 7) (p : Fin 7 → Int) (z : Int)
    (f : ExponentCurve) (h : Fin 7) {t u : Int}
    (first : f.first.eval t = f.first.eval u) (second : f.second.eval t = f.second.eval u) :
    (sevenSquaredThreeNumerator i j k p z f h).eval t = (sevenSquaredThreeNumerator i j k p z f h).eval u :=
  ExponentAffineForm.numerator_eval_congr _ f first second

/-- The required interval for testing each curve. -/
def sevenSquaredThreeParameterBound (i j k : Fin 7) (p : Fin 7 → Int) (z : Int) (f : ExponentCurve) : Int :=
  f.parameterBound (List.ofFn (exponentForms (normalForm i j k p z).2 i j k p z))

/-- The original solution and its bounded representative are on the same
curve and in the same parameter residue class. The original signed
exponents are given by the numerators at the original parameter. -/
theorem sevenSquaredThreeCurves_cover (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (w : Fin 7 → Int) (nonzero : ∀ h, w h ≠ 0)
    (zero : w 0*w 1+(w 0+w 2)*w 3+(w 0+w 2+w 4)*w 5=0) :
    let p := sevenSquaredThreeTemplate i j k w
    let z := w 0-w 1+w 2-w 3+w 4-w 5+w 6
    ∃ f ∈ sevenSquaredThreeCurves i j k p z, ∃ t r,
      let B := sevenSquaredThreeParameterBound i j k p z f
      0<f.denominator ∧ -B ≤ r ∧ r ≤ B ∧ t%(16*f.denominator)=r%(16*f.denominator) ∧
      ∀ h, let n := sevenSquaredThreeNumerator i j k p z f h
        n.eval t=f.denominator*w h ∧ n.eval r%f.denominator=0 ∧
        w h%16=(n.eval r/f.denominator)%16 ∧
        capSquaredExponent 3 (w h)=capSquaredExponent 3 (n.eval r/f.denominator) := by
  have di : i≠j := by intro eq; rw [eq] at ij; omega
  have dk : i≠k := by intro eq; rw [eq] at ij; omega
  have dj : j≠k := by intro eq; rw [eq] at jk; omega
  let p := sevenSquaredThreeTemplate i j k w
  let z := balance w
  have shortNonzero (h : Fin 7) (hi : h≠i) (hj : h≠j) (hk : h≠k) : p h≠0 := by
    simpa [p,sevenSquaredThreeTemplate,replace,hi,hj,hk] using nonzero h
  have reconstruct : fillThree i j k p z (w i) (w j)=w := by
    rw [fillThree_template,fillThree_recovers w i j k di dk dj]
  let frame := normalForm i j k p z
  let uv := frame.2.encode (w i) (w j)
  let forms := exponentForms frame.2 i j k p z
  have live := normalForm_nonconstant i j k ij jk p z shortNonzero
  have eq : frame.1.eval uv.1 uv.2=0 := by
    rw [normalForm_eval i j k ij jk p z (w i) (w j),reconstruct]
    exact zero
  obtain ⟨f,mem,t,r,u',v',lo,hi,same,positive,original,bounded,equal⟩ :=
    frame.1.exists_bounded_representative (List.ofFn forms) live eq
  refine ⟨f,mem,t,r,positive,lo,hi,same,?_⟩
  intro h
  have point : (forms h).eval uv.1 uv.2=w h := by
    rw [exponentForms_eval,reconstruct]
  have tValue := (forms h).numerator_eq original
  have rValue := (forms h).numerator_eq bounded
  have dNe : f.denominator≠0 := by omega
  have evalR : ((forms h).numerator f).eval r/f.denominator=(forms h).eval u' v' := by
    rw [rValue,Int.mul_ediv_cancel_left _ dNe]
  have matched := equal (forms h) (List.mem_ofFn.mpr ⟨h,rfl⟩)
  rw [point,← evalR] at matched
  exact ⟨tValue.trans (congrArg (f.denominator*·) point),Int.emod_eq_zero_of_dvd ⟨_,rValue⟩,matched⟩

private theorem residue_add {a b c d m : Int} (left : a%m=c%m) (right : b%m=d%m) :
    (a+b)%m=(c+d)%m := by
  rw [Int.add_emod a b,Int.add_emod c d,left,right]

private theorem residue_mul {a b c d m : Int} (left : a%m=c%m) (right : b%m=d%m) :
    (a*b)%m=(c*d)%m := by
  rw [Int.mul_emod a b,Int.mul_emod c d,left,right]

private theorem residue_sub {a b c d m : Int} (left : a%m=c%m) (right : b%m=d%m) :
    (a-b)%m=(c-d)%m := by
  rw [Int.sub_emod a b,Int.sub_emod c d,left,right]

private theorem balance_residue {w r : Shape} {m : Int} (same : ∀ h, w h%m=r h%m) :
    balance w%m=balance r%m :=
  residue_add (residue_sub (residue_add (residue_sub (residue_add (residue_sub (same 0) (same 1))
    (same 2)) (same 3)) (same 4)) (same 5)) (same 6)

private theorem area_residue {w r : Shape} {m : Int} (same : ∀ h, w h%m=r h%m) :
    area w%m=area r%m :=
  residue_add (residue_add (residue_mul (same 0) (same 1))
    (residue_mul (residue_add (same 0) (same 2)) (same 3)))
    (residue_mul (residue_add (residue_add (same 0) (same 2)) (same 4)) (same 5))

private theorem fillThree_residue (i j k : Fin 7) (p : Shape) (z : Int) {x y u v m : Int}
    (hx : x%m=u%m) (hy : y%m=v%m) (h : Fin 7) :
    fillThree i j k p z x y h % m = fillThree i j k p z u v h % m := by
  by_cases hk : h=k
  · simp only [fillThree,replace,hk,ite_true]
    exact residue_add (residue_add (residue_mul rfl hx) (residue_mul rfl hy)) rfl
  · by_cases hj : h=j
    · subst h
      simpa [fillThree,replace,hk] using hy
    · by_cases hi : h=i
      · subst h
        simpa [fillThree,replace,hk,hj] using hx
      · simp [fillThree,replace,hk,hj,hi]

private def residueAreaTrace4 (w : Shape) : Bool :=
  area w % 4 == 0 && modularForwardSevenTrace17Packed (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) == 13 &&
    sevenSquaredTraceTest257 w

private theorem fillThree_template_residue (i j k : Fin 7) {p q : Shape} (z x y : Int)
    {m : Int} (same : ∀ h, p h%m=q h%m) (h : Fin 7) :
    fillThree i j k p z x y h % m = fillThree i j k q z x y h % m := by
  have replaceSame {a b : Shape} (h : Fin 7) (e : Int) (equal : ∀ n, a n%m=b n%m) (n : Fin 7) :
      replace a h e n % m = replace b h e n % m := by
    by_cases hn : n=h <;> simp [replace,hn,equal]
  have offsets : offsetThree i j k p z % m = offsetThree i j k q z % m :=
    residue_mul rfl (residue_sub rfl (balance_residue
      (replaceSame k 0 (replaceSame j 0 (replaceSame i 0 same)))))
  by_cases hk : h=k
  · simp only [fillThree,replace,hk,ite_true]
    exact residue_add rfl offsets
  · by_cases hj : h=j
    · subst h
      simp [fillThree,replace,hk]
    · by_cases hi : h=i
      · subst h
        simp [fillThree,replace,hk,hj]
      · simp [fillThree,replace,hk,hj,hi,same]

private theorem residueAreaTrace4_congr {w r : Shape} (same : ∀ h, w h%4=r h%4) :
    residueAreaTrace4 w = residueAreaTrace4 r := by
  unfold residueAreaTrace4
  rw [area_residue same,sevenSquaredTraceTest257_congr same]
  simp only [modularForwardSevenTrace17Packed_eq]
  have trace := sevenSquaredTraceTest17_congr same
  change (modularForwardSevenTrace17 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) == 13) =
    (modularForwardSevenTrace17 (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) == 13) at trace
  rw [trace]

private def residueAreaTrace65537 (w : Shape) : Bool :=
  area w % 16 == 0 && sevenSquaredTraceTest65537Table (fun h => w h % 16)

private def acceptsResiduePair (i j k : Fin 7) (p : Shape) (z : Int) : Bool :=
  (List.range 4).any fun x => (List.range 4).any fun y =>
    residueAreaTrace4 (fillThree i j k p z x y) &&
      (List.range 4).any fun u => (List.range 4).any fun v =>
        residueAreaTrace65537 (fillThree i j k p z ((x:Int)+4*u) ((y:Int)+4*v))

/-- Reject the template when neither alternating difference admits a
pair of residues consistent with the area and modular trace tests. -/
def sevenThreeLongResidueTemplate (i j k : Fin 7) (p : Shape) : Bool :=
  ([0,1] : List Int).all fun z => !(acceptsResiduePair i j k p z)

/-- Reject the template using only the tests of period four. -/
def sevenThreeLongModFourTemplate (i j k : Fin 7) (p : Shape) : Bool :=
  ([0,1] : List Int).all fun z => !((List.range 4).any fun x => (List.range 4).any fun y =>
    residueAreaTrace4 (fillThree i j k p z x y))

/-- Test the area and both period-four traces for a fixed alternating difference. -/
def sevenThreeLongModFourPossible (i j k : Fin 7) (p : Shape) (z : Int) : Bool :=
  (List.range 4).any fun x => (List.range 4).any fun y => residueAreaTrace4 (fillThree i j k p z x y)

private theorem modFourPossible_of_acceptsResiduePair (i j k : Fin 7) (p : Shape) (z : Int)
    (passes : acceptsResiduePair i j k p z = true) :
    sevenThreeLongModFourPossible i j k (fun h => p h%4) z = true := by
  obtain ⟨x,hx,xPass⟩ := List.any_eq_true.mp passes
  obtain ⟨y,hy,yPass⟩ := List.any_eq_true.mp xPass
  have smallPass := (Bool.and_eq_true_iff.mp yPass).1
  rw [residueAreaTrace4_congr (fillThree_template_residue i j k z x y
    (by intro h; rw [Int.emod_emod]))] at smallPass
  exact List.any_eq_true.mpr ⟨x,hx,List.any_eq_true.mpr ⟨y,hy,smallPass⟩⟩

/-- A certificate modulo four supplies the full residue certificate.
Only the fixed exponents modulo four enter the smaller check. -/
theorem sevenThreeLongResidueTemplate_of_modFour (i j k : Fin 7) (p : Shape)
    (checked : sevenThreeLongModFourTemplate i j k (fun h => p h%4) = true) :
    sevenThreeLongResidueTemplate i j k p = true := by
  apply List.all_eq_true.mpr
  intro z mem
  have shortCheck := List.all_eq_true.mp checked z mem
  cases passes : acceptsResiduePair i j k p z
  · rfl
  · have witness := modFourPossible_of_acceptsResiduePair i j k p z passes
    change (!sevenThreeLongModFourPossible i j k (fun h => p h%4) z) = true at shortCheck
    simp [witness] at shortCheck

private theorem fourResidueLift (t : Int) :
    ∃ x ∈ List.range 4, ∃ u ∈ List.range 4, (x:Int)=t%4 ∧ (x:Int)+4*u=t%16 := by
  let x := (t%4).toNat
  let u := (t%16/4).toNat
  refine ⟨x,List.mem_range.mpr ?_,u,List.mem_range.mpr ?_,?_,?_⟩ <;>
    dsimp [x,u] <;> omega

private theorem acceptsResiduePair_of_area_trace (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (w : Shape) (areaZero : area w = 0) (traces : sevenSquaredTraceTests w = true)
    (trace257 : sevenSquaredTraceTest257 w = true) :
    acceptsResiduePair i j k (sevenSquaredThreeTemplate i j k w) (balance w) = true := by
  have different {s t : Fin 7} (order : s.val < t.val) : s ≠ t := by
    intro eq
    simp [eq] at order
  let p := sevenSquaredThreeTemplate i j k w
  let z := balance w
  have reconstruct : fillThree i j k p z (w i) (w j) = w := by
    rw [fillThree_template,fillThree_recovers w i j k (different ij) (different (Nat.lt_trans ij jk)) (different jk)]
  obtain ⟨x,hx,u,hu,x4,x16⟩ := fourResidueLift (w i)
  obtain ⟨y,hy,v,hv,y4,y16⟩ := fourResidueLift (w j)
  let small := fillThree i j k p z x y
  let full := fillThree i j k p z ((x:Int)+4*u) ((y:Int)+4*v)
  have sameSmall (h : Fin 7) : w h%4 = small h%4 := by
    rw [← reconstruct]
    exact fillThree_residue i j k p z (by rw [x4,Int.emod_emod]) (by rw [y4,Int.emod_emod]) h
  have sameFull (h : Fin 7) : w h%16 = full h%16 := by
    rw [← reconstruct]
    exact fillThree_residue i j k p z (by rw [x16,Int.emod_emod]) (by rw [y16,Int.emod_emod]) h
  have smallPass : residueAreaTrace4 small = true := by
    have trace17 := (Bool.and_eq_true_iff.mp traces).1
    change sevenSquaredTraceTest17 w = true at trace17
    rw [sevenSquaredTraceTest17_congr sameSmall] at trace17
    have congrArea := area_residue sameSmall
    rw [areaZero,Int.zero_emod] at congrArea
    rw [sevenSquaredTraceTest257_congr sameSmall] at trace257
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simp [← congrArea],?_⟩,trace257⟩
    rwa [modularForwardSevenTrace17Packed_eq]
  have fullPass : residueAreaTrace65537 full = true := by
    rw [sevenSquaredTraceTests_congr (r := fun h => full h % 16)
      (by intro h; simpa using sameFull h)] at traces
    have trace65537 := (Bool.and_eq_true_iff.mp traces).2
    have congrArea := area_residue sameFull
    rw [areaZero,Int.zero_emod] at congrArea
    simpa [residueAreaTrace65537,← congrArea,sevenSquaredTraceTest65537Table_eq] using trace65537
  exact List.any_eq_true.mpr ⟨x,hx,List.any_eq_true.mpr ⟨y,hy,Bool.and_eq_true_iff.mpr
    ⟨smallPass,List.any_eq_true.mpr ⟨u,hu,List.any_eq_true.mpr ⟨v,hv,fullPass⟩⟩⟩⟩⟩

private theorem acceptsResiduePair_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let w := sevenSquaredSignedExponents a b c d e f g
    acceptsResiduePair i j k (sevenSquaredThreeTemplate i j k w) (balance w) = true := by
  let w := sevenSquaredSignedExponents a b c d e f g
  have zero := (squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit).1
  have traces := sevenSquaredTraceTests_of_necessary
    (sevenSquaredNecessaryTests_of_unitJones v a b c d e f g w rfl ha hb hc hd he hf hg positive factor unit)
  have trace257 := sevenSquaredTraceTest257_of_unitJones v a b c d e f g w rfl
    ha hb hc hd he hf hg positive factor unit
  exact acceptsResiduePair_of_area_trace i j k ij jk w zero traces trace257

/-- A unit-Jones seed passes the period-four tests at its own alternating difference. -/
theorem sevenThreeLongModFourPossible_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let w := sevenSquaredSignedExponents a b c d e f g
    sevenThreeLongModFourPossible i j k (fun h => sevenSquaredThreeTemplate i j k w h % 4)
      (w 0-w 1+w 2-w 3+w 4-w 5+w 6) = true :=
  modFourPossible_of_acceptsResiduePair i j k _ _
    (acceptsResiduePair_of_unitJones v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk factor unit)

/-- Unit Jones leaves a modular residue pair for the actual short template. -/
theorem sevenThreeLongResidueTemplate_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    sevenThreeLongResidueTemplate i j k (sevenSquaredThreeTemplate i j k (sevenSquaredSignedExponents a b c d e f g)) = false := by
  let w := sevenSquaredSignedExponents a b c d e f g
  have difference := (squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit).2
  have diff : balance w = 0 ∨ balance w = 1 := by
    change a.signedCopies-b.signedCopies+c.signedCopies-d.signedCopies+e.signedCopies-f.signedCopies+g.signedCopies=0 ∨
      a.signedCopies-b.signedCopies+c.signedCopies-d.signedCopies+e.signedCopies-f.signedCopies+g.signedCopies=1
    omega
  have possible : acceptsResiduePair i j k (sevenSquaredThreeTemplate i j k w) (balance w) = true :=
    acceptsResiduePair_of_unitJones v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk factor unit
  apply List.all_eq_false.mpr
  refine ⟨balance w,by simpa using diff,?_⟩
  change ¬ (!(acceptsResiduePair i j k (sevenSquaredThreeTemplate i j k w) (balance w))) = true
  simp [possible]

end Jones.TL₄.FoldKernelTransfer
