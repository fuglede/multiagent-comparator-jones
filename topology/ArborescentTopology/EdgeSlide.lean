import ArborescentTopology.SubdivideWalk

/-!
# Removing an edge by sliding the other edges of its colour
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

namespace Folding

variable {E D : List (Edge F)} {a b c o : ℕ}

/-- The vertex `a` will be identified with `b`. First slide all incident
edges of one colour across the chosen edge, with the corresponding
change of labels. -/
def move (a b u : ℕ) := if u = a then b else u

def changeAt (a : ℕ) (g : CoprodI F) (u : ℕ) := if u = a then g else 1

structure Slide (E : List (Edge F)) (a : ℕ) (i : Bool) where
  edge : Edge F
  mem : edge ∈ E
  color : edge.color = i
  target : ℕ
  unit : CoprodI F
  belongs : unit ∈ (of (M := F) (i := i)).range
  ends : move a target edge.src = move a target edge.dst
  cancel : (changeAt a unit edge.src)⁻¹ * edge.label * changeAt a unit edge.dst = 1

theorem slide_exists (h : Walk (shade E i) a 1 b) (v : a ≠ b) : Nonempty (Slide E a i) := by
  have t : ∃ e ∈ shade E i, ¬ (e.src = a ↔ e.dst = a) := by
    by_contra! j
    exact v ((h.keeps (fun u => u = a) j).mp rfl).symm
  obtain ⟨e,m,q⟩ := t
  obtain ⟨k,c⟩ := shade_iff.mp m
  subst i
  by_cases r : e.src = a
  · have l : e.dst ≠ a := fun w => q (iff_of_true r w)
    exact ⟨e,k,rfl,e.dst,e.label,e.belongs,by simp [move,r,l],by simp [changeAt,r,l]⟩
  have l : e.dst = a := by
    by_contra z
    exact q (iff_of_false r z)
  exact ⟨e,k,rfl,e.src,e.label⁻¹,Subgroup.inv_mem _ e.belongs,
    by simp [move,r,l],by simp [changeAt,r,l]⟩

variable (S : Slide E a i)

theorem Slide.allowed (u) : changeAt a S.unit u ∈ (of (M := F) (i := i)).range := by
  unfold changeAt
  split
  · exact S.belongs
  exact Subgroup.one_mem _

def Slide.rewriteEdge (b : ℕ) (e : Edge F) : Edge F :=
  if d : e.color = i then
    ⟨move a S.target e.src,move a S.target e.dst,i,
      (changeAt a S.unit e.src)⁻¹ * e.label * changeAt a S.unit e.dst,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (S.allowed _))
        (by rw [← d];exact e.belongs)) (S.allowed _)⟩
  else ⟨move a b e.src,move a b e.dst,e.color,e.label,e.belongs⟩

def Slide.fold (b : ℕ) := by
  classical
  exact (E.erase S.edge).map (S.rewriteEdge b)

theorem Slide.shorter (b) : (S.fold b).length + 1 = E.length := by
  classical
  rw [fold,List.length_map,List.length_erase_of_mem S.mem]
  have := List.length_pos_of_mem S.mem
  omega

theorem Slide.kept (b) {e : Edge F} (m : e ∈ E) (d : e ≠ S.edge) :
    S.rewriteEdge b e ∈ S.fold b := by
  classical
  exact List.mem_map_of_mem ((List.mem_erase_of_ne d).mpr m)

end Folding

end Jones.Arborescent.Pillow.Geometry.Reduced
