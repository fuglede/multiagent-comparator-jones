import Proofs.ConwayJets

/-!
# Ordinary rational triples from finite box data

The only knot-specific inputs here concern one box at a time. Neither
the two bounds nor a closure identity are hypotheses of the comparison.
-/
namespace Jones.Arborescent.Box
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder Triple

private theorem scale {a b c l w : Rat} (h : -1 ≤ 12*(a*l) ∧ 12*(a*l) ≤ 1 ∧
    0 ≤ a^2*w ∧ 4*(a^2*w) ≤ 1) (x : 0 ≤ b) (y : 0 ≤ c) :
    -(b*c) ≤ 12*(a*b*c)*l ∧ 12*(a*b*c)*l ≤ b*c ∧
    0 ≤ (a*b*c)^2*w ∧ 4*(a*b*c)^2*w ≤ (b*c)^2 := by
  have p := mul_nonneg x y
  have := mul_nonneg p (show 0 ≤ 1+12*(a*l) by grind)
  have := mul_nonneg p (show 0 ≤ 1-12*(a*l) by grind)
  have := mul_nonneg (sq_nonneg (a := b*c)) h.2.2.1
  have := mul_nonneg (sq_nonneg (a := b*c)) (show 0 ≤ 1-4*(a^2*w) by grind)
  grind

/-- Curvature of a raw triple, in the coordinates of the cut theorem. -/
def raw (x y z : Col Rat) := kappa (pair (join (join x y) z) horizontal)

theorem equation {x y z : Col Rat} {a b c t u v i j k w r s : Rat}
    (hx : Data x a t i w) (hy : Data y b u j r) (hz : Data z c v k s)
    (det : t+u+v = a*b*c ∨ t+u+v = -(a*b*c)) :
    12*(raw x y z * D a b c) =
      3*(1-U a b c)^2 - 24*((t+u+v)*(i+j+k)) - 6*(5-U a b c)*D a b c +
        D a b c*(1-D a b c) - 12*(D a b c*(w+r+s)) := by
  have h := close ((hx.log.sum hy.log).sum hz.log) ((hx.spread.sum hy.spread).sum hz.spread)
  have e : (join (join x y) z).a.c^2 * D a b c = 1 := by
    have := hx.inverse
    have := hy.inverse
    have := hz.inverse
    simp only [join,mul,D]
    grind
  have sign : (t+u+v)^2 = D a b c := by unfold D; rcases det with t|t <;> rw [t] <;> grind
  unfold raw U
  have g := congrArg (fun z => z*D a b c) h
  conv at g =>
    rhs
    rw [show ∀ m n : Rat, m*n*D a b c = m*D a b c*n from by intros; grind,e,
        show (t+u+v)^4 = D a b c ^ 2 by grind,sign]
  clear h e sign det
  grind

theorem level_scale {a b c x y z l : Rat} (ha : x*a = 1) (hb : y*b = 1)
    (hc : z*c = 1) (h : 576*l = (x^2-1)*(y^2-1)*(z^2-1)) :
    576*(l*D a b c) = (1-a^2)*(1-b^2)*(1-c^2) := by
  have f : (x^2-1)*a^2 = 1-a^2 := by grind
  have g : (y^2-1)*b^2 = 1-b^2 := by grind
  have j : (z^2-1)*c^2 = 1-c^2 := by grind
  unfold D
  rw [← f,← g,← j]
  grind

private theorem pos_square {x : Rat} (h : x ≠ 0) : 0 < x^2 := by
  by_cases a : 0 < x
  · have := mul_pos a a; grind
  have b : 0 < -x := by grind
  have := mul_pos b b
  grind

private theorem pos_product {a b c x y z : Rat} (h : x*a = 1) (g : y*b = 1)
    (j : z*c = 1) : 0 < D a b c := by
  have inv : x*y*z*(a*b*c) = 1 := by grind
  have nz : a*b*c ≠ 0 := by intro e; rw [e] at inv; grind
  exact pos_square nz

theorem compare {x y z : Col Rat} {a b c t u v i j k w r s : Rat}
    (hx : Data x a t i w) (hy : Data y b u j r) (hz : Data z c v k s)
    (reg : Boxes a b c) (det : t+u+v = a*b*c ∨ t+u+v = -(a*b*c))
    {L K : Int} (hl : 576*(L:Rat) = (x.a.c^2-1)*(y.a.c^2-1)*(z.a.c^2-1))
    (hk : (K:Rat) = raw x y z) : Cap L K := by
  obtain ⟨ap,h⟩ := hx.scaled
  obtain ⟨bp,g⟩ := hy.scaled
  obtain ⟨cp,f⟩ := hz.scaled
  have p := scale h bp cp
  have q := scale g cp ap
  have m := scale f ap bp
  have pos := pos_product hx.inverse hy.inverse hz.inverse
  refine Cap.ordinary a b c ((t+u+v)*(i+j+k)) (D a b c*(w+r+s)) (D a b c) pos
    ⟨⟨ap,bp,cp⟩,reg,?_,?_,level_scale hx.inverse hy.inverse hz.inverse hl,?_⟩
  · unfold S
    rcases det with d|d <;> rw [d] <;> grind
  · unfold T D; grind
  · rw [hk]
    exact equation hx hy hz det

end Jones.Arborescent.Box
