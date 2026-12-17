import ArborescentTopology.ChangeAxis

/-!
# The three summands in coordinates on the cross-polytope
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

open Screen (xy alt switch switch_slice xy_wedge alt_wedge)

def flank (i : Bool) (x : Ball) := SumBall.side false (SumBall.embed i x)

def crown (x : Ball) := SumBall.side true x

theorem quadrants (i : Bool) (s : I) :
    point (around (SumBall.scale false (SumBall.scale i s))) =
      (1/2 - sign i * ((s:ℝ)-1/2), (s:ℝ)-1/2 + sign i/2) := by
  let u := SumBall.scale i s
  have v : around (SumBall.scale false u) = phase u := by
    apply congrArg phase
    simp [SumBall.scale,bit]
    ring
  rw [v,ray_point u.prop.1 u.prop.2]
  cases i
  · have l : 2*(u:ℝ)-1 ≤ 0 := by
      simp [u,SumBall.scale,bit]
      linarith [s.prop.2]
    rw [abs_of_nonpos l]
    simp [u,SumBall.scale,bit,sign]
    constructor <;> ring
  have l : 0 ≤ 2*(u:ℝ)-1 := by
    simp [u,SumBall.scale,bit]
    linarith [s.prop.1]
  rw [abs_of_nonneg l]
  simp [u,SumBall.scale,bit,sign]
  constructor <;> ring

theorem semicircle (s : I) :
    point (around (SumBall.scale true s)) = (|2*(s:ℝ)-1|-1,1-2*(s:ℝ)) := by
  have v : around (SumBall.scale true s) = phase ((s:ℝ)+1) := by
    apply congrArg phase
    simp [SumBall.scale,bit,add_comm]
    ring
  rw [v,point_opposite,ray_point s.prop.1 s.prop.2]
  exact Prod.ext (by dsimp only;ring) (by dsimp only;ring)

def room (x : Ball) := 1-|(xy x).2|-|alt x|

theorem source_flank (i : Bool) (x : Ball) :
    (source (flank i x)).val =
      ((((xy (switch x)).1 + sign i * room (switch x))/2,(xy (switch x)).2),
       ((room (switch x)-sign i*(xy (switch x)).1)/2,alt (switch x))) := by
  obtain ⟨⟨s,d⟩,rfl⟩ := slice_onto x
  rw [flank,embed_slice,← page_scale,source_page,quadrants,room,switch_slice,xy_wedge,alt_wedge]
  simp only [SumBall.coord,SumBall.norm,abs_div,abs_neg,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact Prod.ext (Prod.ext (by dsimp only;ring) rfl) (Prod.ext (by dsimp only;ring) rfl)

theorem source_crown (x : Ball) :
    (source (crown x)).val =
      ((-(xy (switch x)).1,(xy (switch x)).2),
        (|(xy (switch x)).1|-room (switch x),alt (switch x))) := by
  obtain ⟨⟨s,d⟩,rfl⟩ := slice_onto x
  rw [crown,← page_scale,source_page,semicircle,room,switch_slice,xy_wedge,alt_wedge]
  simp only [SumBall.coord,abs_mul,abs_of_nonneg (sub_nonneg.mpr (norm_bounds d).2),
    abs_div,abs_neg,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  unfold SumBall.norm
  exact Prod.ext (Prod.ext (by dsimp only;ring) rfl) (Prod.ext (by dsimp only;ring) rfl)

end Jones.Arborescent.Pillow.Geometry.Weave
