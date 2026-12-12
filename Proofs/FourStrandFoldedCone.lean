/-!
# A cone for the folded trace at the second Alexander root

See notes/four-strand-alexander-roots.md. After taking the sign of the
sine out of a run, its matrix is [[r,c],[c,r-s]], where s is the absolute
sine ratio, r = rho*s, and c is the signed cosine. We check the trace
bound for arbitrary nonempty lists of pairs satisfying the scalar bounds.
The specialization to Alexander roots and the signature argument are
separate from this module.
-/

namespace Jones.TL₄.FoldedCone
open Lean.Grind Std
open Lean.Grind.OrderedRing

structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def mul (x y : Mat R) : Mat R :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩

def det (x : Mat R) := x.a*x.d-x.b*x.c

def tr (x : Mat R) := x.a+x.d

/-- 12 times the matrix in the basis (5,-2), (1,2). -/
def basis (x : Mat R) : Mat R :=
  mul (mul ⟨2,-1,2,5⟩ x) ⟨5,1,-2,2⟩

def positive (x : Mat R) : Prop := 0 < x.a ∧ 0 < x.b ∧ 0 < x.c ∧ 0 < x.d

def run (x : Mat R) : Prop :=
  ∃ r s c : R, x = ⟨r,c,c,r-s⟩ ∧ det x = -1 ∧ 0 < s ∧
    983*s < 1000*r ∧ -(19*s) < 100*c ∧ c < s

private theorem run_pos {x : Mat R} (h : run x) : positive (basis x) := by
  obtain ⟨r,s,c,rfl,_,_,_,_,_⟩ := h
  simp only [positive, basis, mul]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem det_mul (x y : Mat R) : det (mul x y) = det x * det y := by
  simp only [det, mul]
  grind

private theorem pos_mul {x y : Mat R} (hx : positive x) (hy : positive y) :
    positive (mul x y) := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  obtain ⟨he,hf,hg,hh⟩ := hy
  have add_pos {a b : R} (h : 0 < a) (k : 0 < b) : 0 < a+b := by grind
  exact ⟨add_pos (mul_pos ha he) (mul_pos hb hg),
    add_pos (mul_pos ha hf) (mul_pos hb hh),
    add_pos (mul_pos hc he) (mul_pos hd hg),
    add_pos (mul_pos hc hf) (mul_pos hd hh)⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem basis_mul (x y : Mat R) :
    mul (basis x) (basis y) =
      let z := basis (mul x y)
      ⟨12*z.a, 12*z.b, 12*z.c, 12*z.d⟩ := by
  simp only [basis, mul, Mat.mk.injEq]
  grind

private theorem cone_mul {x y : Mat R} (hx : positive (basis x)) (hy : positive (basis y)) :
    positive (basis (mul x y)) := by
  have h := pos_mul hx hy
  rw [basis_mul] at h
  simp only [positive] at h ⊢
  grind

private theorem tr_bound {x : Mat R} (hx : positive (basis x)) (hd : det x = 1) :
    2 < tr x := by
  have ht : tr (basis x) = 12 * tr x := by
    simp only [tr, basis, mul]
    grind
  have he : det (basis x) = 144 := by
    rw [basis, det_mul, det_mul, hd]
    simp only [det]
    grind
  obtain ⟨ha,hb,hc,hd'⟩ := hx
  have hp := mul_pos hb hc
  have hs := sq_nonneg (a := (basis x).a - (basis x).d)
  simp only [det] at he
  simp only [tr] at ht
  apply Classical.byContradiction
  intro bad
  have hle : (basis x).a + (basis x).d ≤ 24 := by unfold tr at bad; grind
  have := mul_nonneg (show 0 ≤ 24 - ((basis x).a + (basis x).d) by grind)
    (show 0 ≤ 24 + ((basis x).a + (basis x).d) by grind)
  grind

/-- Product in word order, with an explicit initial pair for nonemptiness. -/
def product (p : Mat R × Mat R) : List (Mat R × Mat R) → Mat R
  | [] => mul p.1 p.2
  | q :: qs => mul (mul p.1 p.2) (product q qs)

private theorem pair_ok {x y : Mat R} (hx : run x) (hy : run y) :
    positive (basis (mul x y)) ∧ det (mul x y) = 1 := by
  refine ⟨cone_mul (run_pos hx) (run_pos hy), ?_⟩
  obtain ⟨_,_,_,_,hdx,_⟩ := hx
  obtain ⟨_,_,_,_,hdy,_⟩ := hy
  rw [det_mul, hdx, hdy]
  grind

private theorem product_ok (p : Mat R × Mat R) (ps : List (Mat R × Mat R))
    (h : ∀ q ∈ p :: ps, run q.1 ∧ run q.2) :
    positive (basis (product p ps)) ∧ det (product p ps) = 1 := by
  induction ps generalizing p with
  | nil =>
    have hp := h p (by simp)
    exact pair_ok hp.1 hp.2
  | cons q qs ih =>
    have hp := h p (by simp)
    obtain ⟨ha,hb⟩ := pair_ok hp.1 hp.2
    obtain ⟨hc,hd⟩ := ih q (fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [product, det_mul, hb, hd]
    exact ⟨cone_mul ha hc, by grind⟩

theorem two_lt_trace (p : Mat R × Mat R) (ps : List (Mat R × Mat R))
    (h : ∀ q ∈ p :: ps, run q.1 ∧ run q.2) :
    2 < tr (product p ps) :=
  (product_ok p ps h).elim fun hp hd => tr_bound hp hd

end Jones.TL₄.FoldedCone
