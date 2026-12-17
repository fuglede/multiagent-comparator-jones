import ArborescentTopology.TriangleAction

/-!
# A nontrivial triangle group representation for every triple of large denominators
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Triangle

open Complex

def linear (a b c d : ℂ) (z : Pair) : Pair :=
  (a*z.1+b*z.2, c*z.1+d*z.2)

theorem odd (a b c d : ℂ) (z : Pair) : linear a b c d (-z) = -linear a b c d z := by
  ext <;> simp [linear] <;> ring

theorem recurrence {a b c d t : ℂ} (e : a*d - b*c = 1) (u : a+d = t) :
    Recurrence (linear a b c d) t := by
  subst t
  intro z
  apply Prod.ext
  · simp only [linear,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
    grind
  simp only [linear,Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
  grind

/-- Choose diagonal entries for the second matrix by prescribing
its trace and the trace of the product with the first. -/
theorem traces {a : ℂ} (u : a ≠ a⁻¹) (b c : ℂ) :
    ∃ x y : ℂ, x + y = b ∧ x * a + y * a⁻¹ = c := by
  let x := (c - b * a⁻¹) / (a - a⁻¹)
  have f : x * (a - a⁻¹) = c - b * a⁻¹ := div_mul_cancel₀ _ (sub_ne_zero.mpr u)
  exact ⟨x,b-x,by ring,by linear_combination f⟩

theorem generators {m n l : ℕ} (u : 2 ≤ m) (v : 2 ≤ n) (w : 2 ≤ l) :
    ∃ s t : Action, s ^ m = 1 ∧ t ^ n = 1 ∧ (t*s) ^ l = 1 ∧ t*s ≠ 1 := by
  obtain ⟨a,p⟩ := root _ u
  obtain ⟨b,q⟩ := root _ v
  obtain ⟨c,r⟩ := root _ w
  obtain ⟨x,y,h,k⟩ := traces p.distinct (b+b⁻¹) (c+c⁻¹)
  let f := linear a 0 0 a⁻¹
  let g := linear x 1 (x*y-1) y
  have i : Recurrence f (a+a⁻¹) := recurrence (by simp [mul_inv_cancel₀ p.ne]) rfl
  have j : Recurrence g (b+b⁻¹) := recurrence (by ring) h
  have z : Recurrence (g ∘ f) (c+c⁻¹) := by
    have d : g ∘ f = linear (x*a) a⁻¹ ((x*y-1)*a) (y*a⁻¹) := by
      funext t
      simp only [g,f,Function.comp_apply,linear,Prod.mk.injEq]
      constructor <;> ring
    rw [d]
    apply recurrence _ k
    linear_combination mul_inv_cancel₀ p.ne
  obtain ⟨s,e⟩ := p.acts i (odd _ _ _ _)
  obtain ⟨t,d⟩ := q.acts j (odd _ _ _ _)
  have act (z) : (t*s) (pt z) = pt ((g ∘ f) z) := by rw [Equiv.Perm.mul_apply,e,d];rfl
  refine ⟨s,t,p.order i e,q.order j d,r.order z act,?_⟩
  intro o
  have m := act (0,1)
  rw [o,Equiv.Perm.one_apply,same] at m
  rcases m with m|m <;> have t := congrArg Prod.fst m <;>
    simp [f,g,linear,p.ne,p.ne.symm] at t

end Jones.Arborescent.Pillow.Geometry.Triangle
