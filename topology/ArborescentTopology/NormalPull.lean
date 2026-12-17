import ArborescentTopology.NormalRadius

/-!
# Comparing angular periods on a loop at variable radius
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

variable {U : Set Normal} {e : Angle ≃ₜ Angle} {f : Normal → Normal}

open Winding

variable {a b d m n : ℤ} {w : Torus → Angle} {v : Normal}

def insideDisk (r : ℝ) : Set Normal := {z | 0 < radius z ∧ radius z ≤ r}

theorem inside_off {z} (h : z ∈ insideDisk r) : z ∈ punctured := by
  rintro ⟨x,rfl⟩
  exact h.1.ne (radius_zero x).symm

theorem Contains.includes (g : Contains U r) {z} (h : z ∈ insideDisk r) : z ∈ U :=
  (shell_onto (inside_off h)) ▸ g _ ⟨h.1.le,h.2⟩ (ontoTorus z)

def stretch (r : ℝ) (i : I) (z : Normal) :=
  shell (radius z+i.val*(r-radius z)) (ontoTorus z)

theorem stretch_cont : ContinuousOn (Function.uncurry (stretch r))
    (univ ×ˢ punctured) :=
  shell_cont.comp_continuousOn
    ((((radius_cont.comp continuous_snd).add (continuous_fst.subtype_val.mul
      (continuous_const.sub (radius_cont.comp continuous_snd)))).continuousOn).prodMk
        (onto_cont.comp continuous_snd.continuousOn (show MapsTo Prod.snd ((univ : Set I) ×ˢ punctured) punctured from fun _ h => h.2)))

theorem stretch_inside (i : I) (h : v ∈ insideDisk r) : stretch r i v ∈ insideDisk r := by
  have t := sub_nonneg.mpr h.2
  have l := add_pos_of_pos_of_nonneg h.1 (mul_nonneg i.prop.1 t)
  change 0 < radius (shell _ _) ∧ radius (shell _ _) ≤ r
  rw [radius_back l]
  exact ⟨l,by linarith [mul_le_of_le_one_left t i.prop.2]⟩

theorem Transition.angular (p : Transition U e f) (g : Contains U r)
    {l : X → Normal} (c : Continuous l) (d : ∀ x, l x ∈ insideDisk r) :
    SameClass (bearing ∘ f ∘ l) (readAngle f r ∘ ontoTorus ∘ l) := by
  let L (z : I × X) := stretch r z.1 (l z.2)
  have t : Continuous L := stretch_cont.comp_continuous
    (continuous_fst.prodMk (c.comp continuous_snd)) (fun z => ⟨mem_univ _,inside_off (d z.2)⟩)
  have m (z : I × X) : L z ∈ U ∩ punctured :=
    ⟨g.includes (stretch_inside _ (d z.2)),inside_off (stretch_inside _ (d z.2))⟩
  refine SameClass.homotopy (bearing ∘ f ∘ L)
    (bearing_cont.comp_continuous (p.cont.comp_continuous t (fun z => (m z).1))
      (fun z => p.off (m z))) ?_ ?_
  · intro x
    simp [L,stretch,shell_onto (inside_off (d x))]
  intro x
  simp [L,stretch,readAngle]

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
