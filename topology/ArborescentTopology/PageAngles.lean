import ArborescentTopology.PretzelWord

/-!
# Angular coordinates for pages and their radial disk
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

open Comparison (radialDisk radialDisk_continuous radialDisk_onto radialDisk_eq)

def around (s : I) := phase (2*(s:ℝ))

theorem around_cont : Continuous around :=
  phase_quotient.continuous.comp (continuous_const.mul continuous_subtype_val)

theorem around_eq {s t : I} : around s = around t ↔ cyclic s t := by
  rw [around,around,phase_iff,cyclic]
  constructor
  · rintro ⟨k,e⟩
    have a : -1 ≤ k := by exact_mod_cast (show (-1:ℝ) ≤ k by linarith [s.prop.1,t.prop.2])
    have b : k ≤ 1 := by exact_mod_cast (show (k:ℝ) ≤ 1 by linarith [s.prop.2,t.prop.1])
    rcases (show k = 0 ∨ k = -1 ∨ k = 1 by omega) with rfl|rfl|rfl <;> norm_num at e
    · exact .inl (Subtype.ext (by linarith))
    · exact .inr (.inl ⟨Subtype.ext (by change (s:ℝ) = 0;linarith [s.prop.1,t.prop.2]),
        Subtype.ext (by change (t:ℝ) = 1;linarith [s.prop.1,t.prop.2])⟩)
    exact .inr (.inr ⟨Subtype.ext (by change (s:ℝ) = 1;linarith [s.prop.2,t.prop.1]),
      Subtype.ext (by change (t:ℝ) = 0;linarith [s.prop.2,t.prop.1])⟩)
  rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨0,by simp⟩
  · exact ⟨-1,by norm_num⟩
  exact ⟨1,by norm_num⟩

theorem around_onto : Function.Surjective around := by
  intro a
  obtain ⟨x,rfl⟩ := phase_quotient.surjective a
  obtain ⟨k,u,v⟩ := period_reduce (x-1)
  exact ⟨⟨(x-2*k)/2,by constructor <;> linarith⟩,phase_iff.mpr ⟨-k,by push_cast;ring⟩⟩

abbrev PageCoord := I × I × Angle

def inBook (z : PageCoord) := page z.1 (radialDisk z.2)

theorem book_q : IsQuotientMap inBook := by
  refine .of_surjective_continuous ?_ (page_continuous.comp
    (continuous_fst.prodMk (radialDisk_continuous.comp continuous_snd)))
  intro x
  obtain ⟨⟨s,d⟩,rfl⟩ := page_onto x
  obtain ⟨z,rfl⟩ := radialDisk_onto d
  exact ⟨(s,z),rfl⟩

theorem radial_norm (r : I) (a : Angle) :
    SumBall.norm (radialDisk (r,a)).val = (r : ℝ) :=
  Comparison.polar_radius ((r,0),a)

theorem book_eq {s t r u : I} {a b : Angle} :
    inBook (s,r,a) = inBook (t,u,b) ↔
      r = u ∧ (r = 0 ∨ a = b) ∧ (r = 1 ∨ around s = around t) := by
  change page _ (radialDisk _) = page _ (radialDisk _) ↔ _
  rw [page_eq,radialDisk_eq,radial_norm,around_eq,show ((r:ℝ) = 1) ↔ r = 1 from ⟨fun h => Subtype.ext h,fun h => by rw [h];rfl⟩]
  grind

end Jones.Arborescent.Pillow.Geometry.Weave
