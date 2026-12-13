import Init.Grind

/-!
# Slopes for the unknot parameter locus

This checks arithmetic in notes/jones-unknot-loci.md. The column
(p,q) means p times a section boundary plus q times the fiber.
The decomposition and the decision procedure are paper arguments.
-/

namespace Jones.UnknotLoci

abbrev Slope := Int × Int

def shear (a : Int) (v : Slope) : Slope := (v.1, v.2+a*v.1)

def action (x y z w : Int) (v : Slope) : Slope :=
  (x*v.1+y*v.2, z*v.1+w*v.2)

def cross (u v : Slope) : Int := u.1*v.2-u.2*v.1

def primitive (v : Slope) : Prop := ∃ w, cross v w = 1

theorem det (x y z w : Int) (u v : Slope) :
    cross (action x y z w u) (action x y z w v) =
      (x*w-y*z)*cross u v := by
  simp only [cross, action]
  grind

/-- An internal matrix with zero upper-right entry lets us
combine two powers. -/
theorem merge (a b x z w : Int) (unit : x*x = 1) (v : Slope) :
    shear a (action x 0 z w (shear b v)) =
    shear (a+w*x*b) (action x 0 z w v) := by
  apply Prod.ext <;> simp only [shear, action] <;> grind

/-- The factor in the full-product coefficient between successive
visible powers. -/
def linearTerm (v : Slope) : Slope := (0, v.1)

theorem product (x y z w : Int) (v : Slope) :
    linearTerm (action x y z w (linearTerm v)) = (0, y*v.1) := by
  simp [linearTerm, action]

/-- Passing a slope through the product after distance-one fillings. -/
def pass (a : Int) (v : Slope) : Slope := (v.1, -(v.2+a*v.1))

theorem sectionRelation (a b₀ b f : Int) (v : Slope)
    (rel : b₀+b-a*f = 0) (last : v.1*b+v.2*f = 0) :
    (pass a v).1*b₀+(pass a v).2*f = 0 := by
  simp only [pass]
  grind

theorem reversible (a : Int) (v : Slope) : pass a (pass a v) = v := by
  apply Prod.ext <;> simp only [pass] <;> grind

theorem primitivity (a : Int) (v : Slope) (h : primitive v) :
    primitive (pass a v) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨(-(pass a w).1, -(pass a w).2), ?_⟩
  simp only [cross, pass] at *
  grind

end Jones.UnknotLoci
