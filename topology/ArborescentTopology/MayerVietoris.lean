import ArborescentTopology.Connecting

/-!
# The degree zero and degree one exact sequence of a closed union
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

namespace UnionSquare

variable {Z X Y T : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] (Q : UnionSquare Z X Y T)

theorem restrict_injective : Function.Injective Q.restrictZero := by
  intro u v e
  apply Subtype.ext
  funext t
  rcases Q.sides t with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · exact congrArg (fun z : H0 X × H0 Y => z.1.val x) e
  exact congrArg (fun z : H0 X × H0 Y => z.2.val y) e

theorem at_pieces_zero : LinearMap.range Q.restrictZero = LinearMap.ker Q.differenceZero := by
  ext ⟨u,v⟩
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  constructor
  · rintro ⟨w,e⟩
    rw [← e]
    apply Subtype.ext
    funext z
    change (Q.differenceZero (onZero Q.L.continuous w,onZero Q.R.continuous w)).val z = 0
    rw [Q.difference_value]
    change w.val (Q.right (Q.r z)) - w.val (Q.left (Q.l z)) = 0
    rw [Q.seam,sub_self]
  intro e
  have t (z : Z) : u.val (Q.l z) = v.val (Q.r z) := by
    have d := Q.difference_value u v z
    rw [e] at d
    exact (sub_eq_zero.mp d.symm).symm
  let f := Q.write u.val v.val
  have l (x : X) : f (Q.left x) = u.val x := congrFun (Q.write_left _ _) x
  have r (y : Y) : f (Q.right y) = v.val y := Q.write_right _ fun z _ => t z
  have a : ∀ t, ∀ᶠ s in 𝓝 t, f s = f t := by
    intro w
    apply Q.near
    · rintro x rfl
      simp only [l];exact local_value u x
    rintro y rfl
    simp only [r];exact local_value v y
  exact ⟨⟨f,a⟩,Prod.ext (Subtype.ext (funext l)) (Subtype.ext (funext r))⟩

theorem at_seam_zero : LinearMap.range Q.differenceZero = LinearMap.ker Q.connect := by
  ext u
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨f,g⟩,rfl⟩
    have j : Q.Jump (0 : Cochain T ℚ) (Q.differenceZero (f,g)).val :=
      ⟨f.val,g.val,fun x => (local_value f x).mono fun _ e => (sub_eq_zero.mpr e).symm,
        fun y => (local_value g y).mono fun _ e => (sub_eq_zero.mpr e).symm,
        fun z => (Q.difference_value f g z).symm⟩
    exact (Q.connect_eq (a := 0) j).trans (map_zero (boundaries T).mkQ)
  intro k
  obtain ⟨H,d⟩ := (cls_zero _).mp k
  obtain ⟨f,g,l,r,e⟩ := Q.jump u
  let a := f - H ∘ Q.left
  let b := g - H ∘ Q.right
  have j : a ∈ constants X := by
    intro x
    filter_upwards [l x,d.pullback Q.L.continuous x] with y i j
    exact sub_eq_sub_iff_sub_eq_sub.mpr (i.symm.trans j)
  have m : b ∈ constants Y := by
    intro y
    filter_upwards [r y,d.pullback Q.R.continuous y] with z i j
    exact sub_eq_sub_iff_sub_eq_sub.mpr (i.symm.trans j)
  refine ⟨(⟨a,j⟩,⟨b,m⟩),Subtype.ext (funext fun z => ?_)⟩
  rw [Q.difference_value]
  simp only [a,b,Pi.sub_apply,Function.comp_apply,Q.seam,sub_sub_sub_cancel_right,e]

theorem at_total : LinearMap.range Q.connect = LinearMap.ker Q.restrictOne := by
  ext u
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨f,g,l,r,_⟩ := Q.jump v
    exact (Q.restrictions_zero _).mpr ⟨⟨f,l⟩,⟨g,r⟩⟩
  obtain ⟨a,rfl⟩ := represent u
  intro e
  obtain ⟨⟨f,l⟩,⟨g,r⟩⟩ := (Q.restrictions_zero a).mp e
  exact ⟨⟨fun z => g (Q.r z) - f (Q.l z),Q.jump_local l r⟩,
    Q.connect_eq ⟨f,g,l,r,fun _ => rfl⟩⟩

theorem at_pieces_one : LinearMap.range Q.restrictOne = LinearMap.ker Q.differenceOne := by
  ext ⟨u,v⟩
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  constructor
  · rintro ⟨w,e⟩
    obtain ⟨a,rfl⟩ := represent w
    rw [← e]
    apply (Q.difference_class (restrictCycles Q.L.continuous a)
      (restrictCycles Q.R.continuous a)).mpr
    change Exact (pull (pull a.val Q.left) Q.l - pull (pull a.val Q.right) Q.r)
    rw [show pull (pull a.val Q.left) Q.l = pull (pull a.val Q.right) Q.r by
      funext z w; simp only [pull,Q.seam],sub_self]
    exact zero_exact
  obtain ⟨a,rfl⟩ := represent u
  obtain ⟨b,rfl⟩ := represent v
  intro e
  obtain ⟨c,h,l,r⟩ := Q.sew (is_cycle a) (is_cycle b) ((Q.difference_class a b).mp e)
  exact ⟨cls ⟨c,h⟩,Prod.ext ((pull_class _ _ _).mpr l) ((pull_class _ _ _).mpr r)⟩

end UnionSquare

end Jones.Arborescent.Pillow.Geometry.Alexander
