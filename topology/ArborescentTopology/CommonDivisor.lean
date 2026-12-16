import ArborescentTopology.RelativeClass

/-!
# The common-divisor obstruction at a horizontal sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {x y : V}

theorem Primitive.coprime_sum (a : Primitive x) (b : Primitive y)
    (t : ∃ i j : ℤ, i*x.q+j*y.q = 1) : Primitive (x.sum y) := by
  obtain ⟨l,m,e⟩ := a
  obtain ⟨r,s,f⟩ := b
  obtain ⟨i,j,d⟩ := t
  let A := l*i*x.q + l*j*y.q + m*i*x.p - m*j*y.p
  let B := r*j*y.q + r*i*x.q + s*j*y.p - s*i*x.p
  have g : A*x.q + m*j*(x.sum y).p = 1 := by
    calc
      _ = (l*x.q+m*x.p)*(i*x.q+j*y.q) := by unfold A V.sum;ring
      _ = _ := by rw [e,d,one_mul]
  have h : B*y.q + s*i*(x.sum y).p = 1 := by
    calc
      _ = (r*y.q+s*y.p)*(i*x.q+j*y.q) := by unfold B V.sum;ring
      _ = _ := by rw [f,d,one_mul]
  refine ⟨A*B,A*x.q*(s*i)+m*j*(B*y.q + s*i*(x.sum y).p),?_⟩
  calc
    _ = (A*x.q + m*j*(x.sum y).p)*(B*y.q + s*i*(x.sum y).p) := by
      change A*B*(x.q*y.q)+_ = _
      ring
    _ = _ := by rw [g,h,one_mul]

theorem common_class (a : Primitive x) (b : Primitive y) (t : ¬ Primitive (x.sum y)) :
    ∃ (n : ℕ) (g : ZMod n), g ≠ 0 ∧ x.q • g = 0 ∧ y.q • g = 0 := by
  have v : Int.gcd x.q y.q ≠ 1 := by
    intro e
    apply t (a.coprime_sum b ?_)
    refine ⟨Int.gcdA x.q y.q,Int.gcdB x.q y.q,?_⟩
    rw [mul_comm _ x.q,mul_comm _ y.q,← Int.gcd_eq_gcd_ab,e,Int.natCast_one]
  have := ZMod.nontrivial_iff.mpr v
  refine ⟨Int.gcd x.q y.q,1,one_ne_zero,?_,?_⟩
  · rw [zsmul_eq_mul,mul_one,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.gcd_dvd_left _ _
  rw [zsmul_eq_mul,mul_one,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.gcd_dvd_right _ _

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}

theorem common_kernel (p : Profile C.port x) (q : Profile D.port y)
    (t : ¬ Primitive (x.sum y)) : HasKernel (horizontal_sum C D).port := by
  obtain ⟨n,g,h,l,r⟩ := common_class p.primitive q.primitive t
  obtain ⟨a,u,v⟩ := p.extend (y.p • g)
  obtain ⟨b,w,z⟩ := q.extend (-(x.p • g))
  have d : y.p • g ≠ 0 := by
    intro e
    apply h
    exact q.primitive.inject (by rw [r,smul_zero]) (by rw [e,smul_zero])
  have k := v.nonexact C.embedding.continuous p.primitive d
  unfold Traces at v z
  rw [smul_comm x.q,l,smul_zero] at v
  rw [smul_neg,smul_neg,smul_comm y.q,r,smul_zero,neg_zero,neg_neg] at z
  exact sum_kernel u w v z (by rw [smul_comm y.p,neg_add_cancel]) (.inl k)

end Jones.Arborescent.Pillow.Geometry.Periods
