import ArborescentTopology.AnnulusCharts

/-!
# Three-dimensional charts across the final torus gluing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

def full : Interface Torus := ⟨id,seam,IsEmbedding.id,seam.isEmbedding⟩

def minus (z : Band) : Torus × ℝ := (z.2,z.1.val-1)
def plus (z : Band) : Torus × ℝ := (seam.symm z.2,1-z.1.val)

theorem cylinder_meet (x y : Band) :
    minus x = plus y ↔ full.bands.left x = full.bands.right y := by
  rw [full.bands.meet]
  constructor
  · intro j
    have e : x.2 = seam.symm y.2 ∧ x.1.val-1 = 1-y.1.val := Prod.mk.inj j
    refine ⟨x.2,Prod.ext (Subtype.ext ?_) rfl,Prod.ext (Subtype.ext ?_) ?_⟩
    · change x.1.val = 1
      linarith [x.1.prop.2,y.1.prop.2]
    · change y.1.val = 1
      linarith [x.1.prop.2,y.1.prop.2]
    exact (seam.apply_symm_apply _).symm.trans (congrArg seam e.1.symm)
  rintro ⟨t,rfl,rfl⟩
  change (t,((1:I):ℝ)-1) = (seam.symm (seam t),1-((1:I):ℝ))
  simp

def cylinder : full.bands.Space → Torus × ℝ :=
  full.bands.combine (f := minus) (g := plus)
    (fun z => (cylinder_meet _ _).mpr (full.bands.seam z))

theorem cylinder_embedding : IsEmbedding cylinder := by
  have a : Continuous minus := continuous_snd.prodMk
    ((continuous_subtype_val.comp continuous_fst).sub continuous_const)
  have b : Continuous plus := (seam.symm.continuous.comp continuous_snd).prodMk
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  have c : Continuous cylinder := full.bands.continuous_combine _ a b
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro u v
  rcases full.bands.sides u with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases full.bands.sides v with ⟨y,rfl⟩|⟨y,rfl⟩
  · intro h
    obtain ⟨j,k⟩ := Prod.mk.inj (show (x.2,x.1.val-1) = (y.2,y.1.val-1) from h)
    exact congrArg full.bands.left (Prod.ext (Subtype.ext (sub_left_inj.mp k)) j)
  · exact (cylinder_meet x y).mp
  · exact fun h => ((cylinder_meet y x).mp h.symm).symm
  intro h
  obtain ⟨j,k⟩ := Prod.mk.inj (show (seam.symm x.2,1-x.1.val) = (seam.symm y.2,1-y.1.val) from h)
  exact congrArg full.bands.right (Prod.ext (Subtype.ext (sub_right_inj.mp k)) (seam.symm.injective j))

theorem cylinder_near (t : Torus) : Set.range cylinder ∈ 𝓝 (t,(0:ℝ)) := by
  filter_upwards [continuous_snd.continuousAt.eventually
    (show ∀ᶠ r in 𝓝 (t,(0:ℝ)).2, r ∈ Set.Ioo (-1) 1 from
      Ioo_mem_nhds (by norm_num) (by norm_num))] with z h
  obtain ⟨a,b⟩ := h
  rcases le_total z.2 0 with k|k
  · let s : I := ⟨1+z.2,by constructor <;> linarith⟩
    exact ⟨full.bands.left (s,z.1),Prod.ext rfl (show 1+z.2-1=z.2 by ring)⟩
  let s : I := ⟨1-z.2,by constructor <;> linarith⟩
  exact ⟨full.bands.right (s,seam z.1),Prod.ext (seam.symm_apply_apply _)
    (show 1-(1-z.2)=z.2 by ring)⟩

theorem cylinder_chart (t : Torus) : Euclidean (full.bands.left (atWall t)) := by
  have j : cylinder (full.bands.left (atWall t)) = (t,0) := by
    change (t,((1:I):ℝ)-1) = _
    simp
  apply Around.pull cylinder_embedding (by rw [j];exact cylinder_near _)
  rw [j]
  exact (torus_chart t).prod (show Around ℝ (0:ℝ) from ⟨.refl _,trivial⟩)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

theorem Bordered.close (p : Bordered C.port) (q : Bordered D.port) :
    Nonempty (ChartedSpace Space (filling C D).Space) := by
  apply charted
  intro x
  by_cases e : full.Surface C D x
  · obtain ⟨F⟩ := p.collar
    obtain ⟨G⟩ := q.collar
    have j : ∃ t, full.put F G (full.bands.left (atWall t)) = x := by
      rcases e with ⟨t,rfl⟩|⟨t,rfl⟩
      · exact ⟨t,congrArg (filling C D).left (F.wall t)⟩
      exact ⟨seam.symm t,(congrArg (filling C D).left (F.wall (seam.symm t))).trans
        ((filling_seam C D _).trans (congrArg ((filling C D).right ∘ D.port)
          (seam.apply_symm_apply t)))⟩
    obtain ⟨t,rfl⟩ := j
    exact (cylinder_chart t).push (full.embedding F G) (full.near F G e)
  exact full.away p q e

end Jones.Arborescent.Pillow.Geometry.Charts
