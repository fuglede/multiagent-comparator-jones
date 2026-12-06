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

private def integralRankOneCurve (A B D d r : Int) : ExponentCurve :=
  ⟨1, ⟨0,d,r⟩, ⟨A*d,2*A*r+B,(A*r*r+B*r+D)/d⟩⟩

private def integralRankOneCurves (A B C D : Int) : List ExponentCurve :=
  if C=0 then (sevenSquaredAreaRoots A B D).map fun u =>
    ⟨1,ExponentQuadratic.const u,ExponentQuadratic.linearTerm 1⟩
  else
    let d := C.natAbs
    let s : Int := if 0 < C then -1 else 1
    (List.range d).filterMap fun (n : Nat) =>
      let r : Int := (n : Int)
      if (A*r*r+B*r+D) % d = 0 then some (integralRankOneCurve (s*A) (s*B) (s*D) d r)
      else none

private def rankOneCurves (A B C D : Int) : List ExponentCurve :=
  if A=0 ∧ C≠0 then
    let g : Int := Int.gcd B C
    if D % g = 0 then integralRankOneCurves 0 (B/g) (C/g) (D/g) else []
  else integralRankOneCurves A B C D

/-- The curves and constant pairs to check for the given area equation. -/
def ExponentConic.curves : ExponentConic → List ExponentCurve
  | .rankOne monic B C D => rankOneCurves (if monic then 1 else 0) B C D
  | .split B C D => splitCurves B C D

private theorem integralRankOneCurves_denominator (A B C D : Int) (f : ExponentCurve)
    (mem : f ∈ integralRankOneCurves A B C D) : f.denominator = 1 := by
  by_cases zero : C = 0
  · simp only [integralRankOneCurves,zero,ite_true] at mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  · simp only [integralRankOneCurves,zero,ite_false] at mem
    obtain ⟨r,_,hr⟩ := List.mem_filterMap.mp mem
    by_cases good : (A*(r:Int)*r+B*r+D) % (C.natAbs:Int) = 0
    · simp only [good,ite_true,Option.some.injEq] at hr
      subst f
      rfl
    · simp [good] at hr

/-- The parameterizations constructed by the area solver are integral. -/
theorem ExponentConic.curves_denominator {equation : ExponentConic} {f : ExponentCurve}
    (mem : f ∈ equation.curves) : f.denominator = 1 := by
  cases equation with
  | rankOne monic B C D =>
    let A : Int := if monic then 1 else 0
    change f ∈ rankOneCurves A B C D at mem
    by_cases linear : A = 0 ∧ C ≠ 0
    · rw [rankOneCurves,ite_eq_left linear] at mem
      dsimp only at mem
      by_cases divides : D % (Int.gcd B C : Int) = 0
      · rw [ite_eq_left divides] at mem
        exact integralRankOneCurves_denominator _ _ _ _ f mem
      · rw [ite_eq_right divides] at mem
        exact False.elim (List.not_mem_nil mem)
    · rw [rankOneCurves,ite_eq_right linear] at mem
      exact integralRankOneCurves_denominator _ _ _ _ f mem
  | split B C D =>
    change f ∈ splitCurves B C D at mem
    by_cases zero : B*C-D = 0
    · simp only [splitCurves,zero,ite_true,List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl | rfl <;> rfl
    · simp only [splitCurves,zero,ite_false] at mem
      obtain ⟨u,_,hu⟩ := List.mem_filterMap.mp mem
      split at hu
      · cases hu
        rfl
      · contradiction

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

private theorem integralRankOneCurves_cover {A B C D x y : Int} (leading : A=0 ∨ A=1)
    (nonconstant : A≠0 ∨ B≠0 ∨ C≠0) (h : A*x*x+B*x+C*y+D=0) :
    ∃ f ∈ integralRankOneCurves A B C D, 0 < f.denominator ∧ ∃ t, f.Represents t x y := by
  by_cases fixed : C=0
  · have nonzero : ¬(A=0 ∧ B=0 ∧ D=0) := by omega
    have root : A*x*x+B*x+D=0 := by simpa [fixed] using h
    refine ⟨⟨1,ExponentQuadratic.const x,ExponentQuadratic.linearTerm 1⟩,?_,by change (0:Int)<1; decide,y,?_⟩
    · simp only [integralRankOneCurves,fixed,ite_true]
      exact List.mem_map.mpr ⟨x,mem_sevenSquaredAreaRoots leading nonzero root,rfl⟩
    · simp [ExponentCurve.Represents]
  · let d : Int := C.natAbs
    let s : Int := if 0 < C then -1 else 1
    have positive : 0 < d := Int.natCast_pos.mpr (Int.natAbs_pos.mpr fixed)
    have dn : d ≠ 0 := by omega
    let r := x%d
    let t := x/d
    have rx : r+d*t=x := by simpa [r,t,Int.mul_comm] using Int.emod_add_ediv_mul x d
    have rlo : 0 ≤ r := Int.emod_nonneg _ dn
    have rhi : r < d := Int.emod_lt_of_pos _ positive
    have rcast : (r.toNat : Int) = r := Int.toNat_of_nonneg rlo
    have dy : d*y = s*(A*x*x+B*x+D) := by
      by_cases cp : 0<C
      · have dd : d=C := Int.natAbs_of_nonneg (by omega)
        simp only [s,cp,ite_true,dd]
        grind only
      · have dd : d= -C := by dsimp [d]; omega
        simp only [s,cp,ite_false,dd]
        grind only
    have dvd : d ∣ A*r*r+B*r+D := by
      have factor : A*r*r+B*r+D = d*(s*y-((A*d*t+(2*A*r+B))*t)) := by
        by_cases cp : 0<C <;> simp only [s,cp,ite_true,ite_false] at dy ⊢ <;>
          rw [← rx] at dy <;> grind only
      exact ⟨_,factor⟩
    refine ⟨integralRankOneCurve (s*A) (s*B) (s*D) d r,?_,by change (0 : Int) < 1; decide,t,?_⟩
    · simp only [integralRankOneCurves,fixed,ite_false]
      apply List.mem_filterMap.mpr
      refine ⟨r.toNat,List.mem_range.mpr (by omega),?_⟩
      rw [rcast]
      simp [Int.emod_eq_zero_of_dvd dvd,d,s]
    · have eq : d*y = (s*A*r*r+(s*B)*r+s*D)+(((s*A)*d*t+(2*(s*A)*r+s*B))*t)*d := by
        rw [dy,← rx]
        grind only
      have value := congrArg (· / d) eq
      rw [Int.mul_ediv_cancel_left _ dn, Int.add_mul_ediv_right _ _ dn] at value
      constructor
      · simpa [ExponentCurve.Represents,integralRankOneCurve,ExponentQuadratic.eval,Int.add_comm] using rx
      · simp only [integralRankOneCurve,ExponentQuadratic.eval,Int.one_mul]
        rw [value]
        have base : s*A*r*r+(s*B)*r+s*D = (s*A*r+s*B)*r+s*D := by grind only
        rw [base]
        omega

private theorem rankOneCurves_cover {A B C D x y : Int} (leading : A=0 ∨ A=1)
    (nonconstant : A≠0 ∨ B≠0 ∨ C≠0) (h : A*x*x+B*x+C*y+D=0) :
    ∃ f ∈ rankOneCurves A B C D, 0 < f.denominator ∧ ∃ t, f.Represents t x y := by
  by_cases linear : A=0 ∧ C≠0
  · obtain ⟨rfl,cne⟩ := linear
    let g : Int := Int.gcd B C
    have gn : g ≠ 0 := by
      intro zero
      have zeros : Int.gcd B C = 0 := by omega
      exact cne (Int.gcd_eq_zero_iff.mp zeros).2
    have bEq : g*(B/g)=B := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_left _ _)
    have cEq : g*(C/g)=C := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_right _ _)
    have dDvd : g ∣ D := by
      refine ⟨-(B/g*x+C/g*y),?_⟩
      grind only
    have dEq : g*(D/g)=D := Int.mul_ediv_cancel_of_dvd dDvd
    have cLive : C/g ≠ 0 := by intro zero; rw [zero,Int.mul_zero] at cEq; exact cne cEq.symm
    have scaled : g*(0*x*x+(B/g)*x+(C/g)*y+D/g)=0 := by grind only
    have reduced := (Int.mul_eq_zero.mp scaled).resolve_left gn
    obtain ⟨f,mem,pos,t,rep⟩ := integralRankOneCurves_cover (Or.inl rfl) (Or.inr (Or.inr cLive)) reduced
    refine ⟨f,?_,pos,t,rep⟩
    have rem := Int.emod_eq_zero_of_dvd dDvd
    simpa [rankOneCurves,cne,g,rem] using mem
  · simpa only [rankOneCurves,linear,ite_false] using integralRankOneCurves_cover leading nonconstant h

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

/-- A change of parameter that fixes both curve coordinates fixes each numerator. -/
theorem ExponentAffineForm.numerator_eval_congr (a : ExponentAffineForm) (f : ExponentCurve) {t u : Int}
    (first : f.first.eval t = f.first.eval u) (second : f.second.eval t = f.second.eval u) :
    (a.numerator f).eval t = (a.numerator f).eval u := by
  simp only [numerator,ExponentQuadratic.eval_add,ExponentQuadratic.eval_scale,ExponentQuadratic.eval_const,first,second]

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
