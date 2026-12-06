import Proofs.FourStrandSquaredSevenTwoLong
import Proofs.FourStrandQuadraticExponentResidues

/-!
# Solving the area equations for three longer runs

After the alternating difference eliminates one signed exponent, the
area equation is affine, monic in one variable, or split. Integer solutions
lie on finitely many rational polynomial curves or at finitely many
shifted divisor pairs.
-/

namespace Jones.TL₄.FoldKernelTransfer

/-- Two exponent numerators with a common denominator. -/
structure ExponentCurve where
  denominator : Int
  first : ExponentQuadratic
  second : ExponentQuadratic
  deriving Repr

/-- The parameter `t` represents the integer exponents `x` and `y`. -/
def ExponentCurve.Represents (f : ExponentCurve) (t x y : Int) : Prop :=
  f.first.eval t = f.denominator*x ∧ f.second.eval t = f.denominator*y

/-- The two normal forms of the binary area equation. -/
inductive ExponentConic where
  | rankOne (monic : Bool) (linearX linearY constant : Int)
  | split (linearX linearY constant : Int)
  deriving Repr

/-- Evaluate the normal form on the two free exponents. -/
def ExponentConic.eval (equation : ExponentConic) (x y : Int) : Int :=
  match equation with
  | .rankOne monic B C D => (if monic then 1 else 0)*x*x+B*x+C*y+D
  | .split B C D => x*y+B*x+C*y+D

/-- A rank-one form has a nonzero variable coefficient. -/
def ExponentConic.nonconstant : ExponentConic → Prop
  | .rankOne monic B C _ => monic=true ∨ B≠0 ∨ C≠0
  | .split _ _ _ => True

private def centeredRange (radius : Nat) : List Int :=
  (List.range (2*radius+1)).map fun n : Nat => (n:Int)-radius

private theorem mem_centeredRange {radius : Nat} {n : Int} (h : n.natAbs ≤ radius) : n ∈ centeredRange radius := by
  refine List.mem_map.mpr ⟨(n+radius).toNat,List.mem_range.mpr (by omega),?_⟩
  omega

private def splitCurves (B C D : Int) : List ExponentCurve :=
  let t := B*C-D
  if t=0 then
    [⟨1,ExponentQuadratic.const (-C),ExponentQuadratic.linearTerm 1⟩,
     ⟨1,ExponentQuadratic.linearTerm 1,ExponentQuadratic.const (-B)⟩]
  else
    (centeredRange t.natAbs).filterMap fun u =>
      if u≠0 && t%u=0 then some ⟨1,ExponentQuadratic.const (u-C),ExponentQuadratic.const (t/u-B)⟩
      else none

private def rankOneCurves (A B C D : Int) : List ExponentCurve :=
  if C=0 then (sevenSquaredAreaRoots A B D).map fun u =>
    ⟨1,ExponentQuadratic.const u,ExponentQuadratic.linearTerm 1⟩
  else
    let d := (C.natAbs : Int)
    let s : Int := if 0 < C then -1 else 1
    [⟨d,ExponentQuadratic.linearTerm d,⟨s*A,s*B,s*D⟩⟩]

/-- The curves and constant pairs to check for the given area equation. -/
def ExponentConic.curves : ExponentConic → List ExponentCurve
  | .rankOne monic B C D => rankOneCurves (if monic then 1 else 0) B C D
  | .split B C D => splitCurves B C D

private theorem splitCurves_cover {B C D x y : Int} (h : x*y+B*x+C*y+D=0) :
    ∃ f ∈ splitCurves B C D, 0 < f.denominator ∧ ∃ t, f.Represents t x y := by
  let u := x+C
  let v := y+B
  let T := B*C-D
  have product : u*v = T := by dsimp [u,v,T]; grind only
  by_cases zero : T=0
  · have uv : u*v=0 := product.trans zero
    rcases Int.mul_eq_zero.mp uv with hu | hv
    · have eq : x= -C := by dsimp [u] at hu; omega
      refine ⟨⟨1,ExponentQuadratic.const (-C),ExponentQuadratic.linearTerm 1⟩,?_,by change (0:Int)<1; decide,y,?_⟩
      · simp [splitCurves,T,zero]
      · simp [ExponentCurve.Represents,eq]
    · have eq : y= -B := by dsimp [v] at hv; omega
      refine ⟨⟨1,ExponentQuadratic.linearTerm 1,ExponentQuadratic.const (-B)⟩,?_,by change (0:Int)<1; decide,x,?_⟩
      · simp [splitCurves,T,zero]
      · simp [ExponentCurve.Represents,eq]
  · have un : u≠0 := by intro hu; rw [hu,Int.zero_mul] at product; exact zero product.symm
    have vn : v≠0 := by intro hv; rw [hv,Int.mul_zero] at product; exact zero product.symm
    have abs : u.natAbs*v.natAbs=T.natAbs := by rw [← Int.natAbs_mul,product]
    have bound : u.natAbs ≤ T.natAbs := by
      rw [← abs]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr vn)
    have div : T/u=v := by rw [← product,Int.mul_ediv_cancel_left _ un]
    have rem : T%u=0 := Int.emod_eq_zero_of_dvd ⟨v,product.symm⟩
    refine ⟨⟨1,ExponentQuadratic.const (u-C),ExponentQuadratic.const (T/u-B)⟩,?_,by change (0:Int)<1; decide,0,?_⟩
    · simp only [splitCurves,show B*C-D≠0 from zero,ite_false]
      apply List.mem_filterMap.mpr
      exact ⟨u,mem_centeredRange bound,by simp [un,rem,T]⟩
    · simp [ExponentCurve.Represents,div,u,v]

private theorem rankOneCurves_cover {A B C D x y : Int} (leading : A=0 ∨ A=1)
    (nonconstant : A≠0 ∨ B≠0 ∨ C≠0) (h : A*x*x+B*x+C*y+D=0) :
    ∃ f ∈ rankOneCurves A B C D, 0 < f.denominator ∧ ∃ t, f.Represents t x y := by
  by_cases fixed : C=0
  · have nonzero : ¬(A=0 ∧ B=0 ∧ D=0) := by omega
    have root : A*x*x+B*x+D=0 := by simpa [fixed] using h
    refine ⟨⟨1,ExponentQuadratic.const x,ExponentQuadratic.linearTerm 1⟩,?_,by change (0:Int)<1; decide,y,?_⟩
    · simp only [rankOneCurves,fixed,ite_true]
      exact List.mem_map.mpr ⟨x,mem_sevenSquaredAreaRoots leading nonzero root,rfl⟩
    · simp [ExponentCurve.Represents]
  · let d := (C.natAbs : Int)
    let s : Int := if 0 < C then -1 else 1
    have positive : 0 < d := by
      dsimp [d]
      exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr fixed)
    refine ⟨⟨d,ExponentQuadratic.linearTerm d,⟨s*A,s*B,s*D⟩⟩,?_,positive,x,?_⟩
    · simp [rankOneCurves,fixed,d,s]
    · constructor
      · simp
      · change (s*A*x+s*B)*x+s*D=d*y
        by_cases cp : 0 < C
        · have dd : d=C := Int.natAbs_of_nonneg (by omega)
          simp only [s,cp,ite_true,dd]
          grind only
        · have dd : d= -C := by dsimp [d]; omega
          simp only [s,cp,ite_false,dd]
          grind only

/-- Every solution of a nonconstant area equation belongs to a listed
curve, including the two lines of a degenerate split equation. -/
theorem ExponentConic.curves_cover (equation : ExponentConic) {x y : Int}
    (live : equation.nonconstant) (zero : equation.eval x y = 0) :
    ∃ f ∈ equation.curves, 0 < f.denominator ∧ ∃ t, f.Represents t x y := by
  cases equation with
  | rankOne monic B C D =>
    cases monic <;> simp [eval,curves,nonconstant] at live zero ⊢
    · exact rankOneCurves_cover (A := 0) (Or.inl rfl) (by simpa using live) (by simpa using zero)
    · exact rankOneCurves_cover (A := 1) (Or.inr rfl) (Or.inl (by decide)) (by simpa using zero)
  | split B C D => exact splitCurves_cover zero

/-- An original signed exponent expressed using the two free exponents. -/
structure ExponentAffineForm where
  first : Int
  second : Int
  constant : Int
  deriving Repr

/-- Evaluate the signed exponent. -/
def ExponentAffineForm.eval (a : ExponentAffineForm) (x y : Int) : Int := a.first*x+a.second*y+a.constant

/-- Substitute a curve while retaining its common denominator. -/
def ExponentAffineForm.numerator (a : ExponentAffineForm) (f : ExponentCurve) : ExponentQuadratic :=
  ((f.first.scale a.first).add (f.second.scale a.second)).add (ExponentQuadratic.const (a.constant*f.denominator))

/-- Evaluation of a substituted numerator on an integral parameter. -/
theorem ExponentAffineForm.numerator_eq (a : ExponentAffineForm) {f : ExponentCurve} {t x y : Int}
    (rep : f.Represents t x y) : (a.numerator f).eval t = f.denominator*(a.eval x y) := by
  unfold numerator eval
  simp only [ExponentQuadratic.eval_add,ExponentQuadratic.eval_scale,ExponentQuadratic.eval_const,rep.1,rep.2]
  grind only

/-- The numerators whose divisibility, residues, and capped values must be
preserved when checking a curve. -/
def ExponentCurve.numerators (f : ExponentCurve) (forms : List ExponentAffineForm) : List ExponentQuadratic :=
  f.first :: f.second :: forms.map (·.numerator f)

/-- The symmetric bound on the curve parameters required by the residue
and capped-coefficient tests. -/
def ExponentCurve.parameterBound (f : ExponentCurve) (forms : List ExponentAffineForm) : Int :=
  ExponentQuadratic.radius (f.numerators forms) f.denominator+16*f.denominator

private theorem ExponentCurve.divides_of_represents {f : ExponentCurve} {t x y : Int}
    (rep : f.Represents t x y) : f.first.eval t%f.denominator=0 ∧ f.second.eval t%f.denominator=0 := by
  rw [rep.1,rep.2]
  simp

/-- An integral solution on a curve has a bounded representative with
identical residues and capped values at every listed affine exponent. -/
theorem ExponentCurve.exists_bounded_representative (f : ExponentCurve) (forms : List ExponentAffineForm)
    (positive : 0 < f.denominator) {t x y : Int} (rep : f.Represents t x y) :
    ∃ r x' y', -f.parameterBound forms ≤ r ∧ r ≤ f.parameterBound forms ∧
      t%(16*f.denominator)=r%(16*f.denominator) ∧ f.Represents r x' y' ∧
      ∀ a ∈ forms, (a.eval x y)%16=(a.eval x' y')%16 ∧
        capSquaredExponent 3 (a.eval x y)=capSquaredExponent 3 (a.eval x' y') := by
  obtain ⟨r,lo,hi,sameClass,residues⟩ := ExponentQuadratic.exists_bounded_parameter (f.numerators forms) f.denominator t positive
  have actual := f.divides_of_represents rep
  have first := (residues f.first (by simp [numerators])).1.symm.trans actual.1
  have second := (residues f.second (by simp [numerators])).1.symm.trans actual.2
  let x' := f.first.eval r/f.denominator
  let y' := f.second.eval r/f.denominator
  have rep' : f.Represents r x' y' :=
    ⟨(Int.mul_ediv_cancel_of_emod_eq_zero first).symm,(Int.mul_ediv_cancel_of_emod_eq_zero second).symm⟩
  refine ⟨r,x',y',lo,hi,sameClass,rep',?_⟩
  intro a mem
  have found := residues (a.numerator f) (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,mem,rfl⟩)))
  have tValue : (a.numerator f).eval t/f.denominator = a.eval x y := by
    rw [a.numerator_eq rep,Int.mul_ediv_cancel_left _ (by omega)]
  have rValue : (a.numerator f).eval r/f.denominator = a.eval x' y' := by
    rw [a.numerator_eq rep',Int.mul_ediv_cancel_left _ (by omega)]
  rw [tValue,rValue] at found
  exact found.2

/-- A nonconstant area equation reduces to bounded checks on finitely
many curves, preserving the trace residues and capped exponents. -/
theorem ExponentConic.exists_bounded_representative (equation : ExponentConic)
    (forms : List ExponentAffineForm) {x y : Int} (live : equation.nonconstant) (zero : equation.eval x y=0) :
    ∃ f ∈ equation.curves, ∃ t r x' y', -f.parameterBound forms ≤ r ∧ r ≤ f.parameterBound forms ∧
      t%(16*f.denominator)=r%(16*f.denominator) ∧ 0 < f.denominator ∧
      f.Represents t x y ∧ f.Represents r x' y' ∧
      ∀ a ∈ forms, (a.eval x y)%16=(a.eval x' y')%16 ∧
        capSquaredExponent 3 (a.eval x y)=capSquaredExponent 3 (a.eval x' y') := by
  obtain ⟨f,mem,positive,t,rep⟩ := equation.curves_cover live zero
  obtain ⟨r,x',y',lo,hi,sameClass,rep',equal⟩ := f.exists_bounded_representative forms positive rep
  exact ⟨f,mem,t,r,x',y',lo,hi,sameClass,positive,rep,rep',equal⟩

end Jones.TL₄.FoldKernelTransfer
