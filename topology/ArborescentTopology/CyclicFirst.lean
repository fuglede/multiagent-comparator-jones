import ArborescentTopology.PeriodChange

/-!
# The abelianized fundamental group from its additive periods
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X H : Type} [TopologicalSpace X] [AddCommGroup H] {v : V} {i : Torus → X} {n : ℤ}

theorem Profile.cyclic (P : Profile i v) : Cyclic i v 0 where
  primitive := P.primitive
  restrict t := by
    obtain ⟨a,u,w⟩ := P.restrict t
    exact ⟨a,u,zero_smul _ _,w⟩
  extend a _ := P.extend a

structure Generates (x : H) (n : ℤ) : Prop where
  killed : n • x = 0
  unique : ∀ {G : Type} [AddCommGroup G] (f g : H →+ G), f x = g x → f = g
  lift : ∀ {G : Type} [AddCommGroup G] (a : G), n • a = 0 → ∃ f : H →+ G, f x = a

theorem Generates.cyclic {x : H} (p : Generates x n) :
    Nonempty (H ≃+ ZMod n.natAbs) := by
  have t : n • (1 : ZMod n.natAbs) = 0 := by
    rw [zsmul_eq_mul,mul_one,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natAbs_dvd]
  obtain ⟨f,e⟩ := p.lift _ t
  have u : zmultiplesHom H x (n.natAbs : ℤ) = 0 := by
    rw [zmultiplesHom_apply]
    have a := p.killed
    rcases Int.natAbs_eq n with r|r
    · rwa [r] at a
    rwa [r,neg_smul,neg_eq_zero] at a
  let g := ZMod.lift n.natAbs ⟨zmultiplesHom H x,u⟩
  have w (a : ℤ) : g a = a • x := ZMod.lift_coe _ _ _
  have j : g.comp f = AddMonoidHom.id H := by
    apply p.unique
    rw [AddMonoidHom.comp_apply,e,← Int.cast_one,w,one_zsmul]
    rfl
  refine ⟨AddEquiv.ofBijective f ⟨Function.LeftInverse.injective (g := g)
    (fun z => DFunLike.congr_fun j z),fun z => ?_⟩⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective z
  exact ⟨a • x,by rw [map_zsmul,e,zsmul_eq_mul,mul_one]⟩

variable [LocallyPathConnectedSpace X] [PathConnectedSpace X]

theorem Cyclic.generator (p : Cyclic i v n) (k : Continuous i) (s : Small X) (x : X) :
    ∃ a : First X x, Generates a n := by
  obtain ⟨c,h,t⟩ := s.all_evaluations x (AddMonoidHom.id (First X x))
  obtain ⟨a,u,m,_⟩ := p.restrict h
  have j {G : Type} [AddCommGroup G] (f : First X x →+ G) : evaluate (h.map f) x = f := by
    rw [evaluate_map h,t,AddMonoidHom.comp_id]
  refine ⟨a,m,?_,?_⟩
  · intro G _ f g e
    have d := (p.exact_iff k (h.map f) (h.map g) (u.map f) (u.map g)).mpr e
    rwa [same_evaluation (h.map f) (h.map g) x,j,j] at d
  intro G _ b e
  obtain ⟨d,r,w⟩ := p.extend b e
  let f := evaluate r x
  exact ⟨f,(p.exact_iff k (h.map f) r (u.map f) w).mp
    ((same_evaluation (h.map f) r x).mpr (j f))⟩

theorem Cyclic.abelianization (p : Cyclic i v n) (k : Continuous i) (s : Small X) (x : X) :
    Nonempty (First X x ≃+ ZMod n.natAbs) := by
  obtain ⟨_,u⟩ := p.generator k s x
  exact u.cyclic

end Jones.Arborescent.Pillow.Geometry.Periods
