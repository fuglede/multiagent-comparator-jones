import ArborescentTopology.EdgeSlide

/-!
# Keeping all loop labels when folding a path with identity label
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

namespace Folding

variable {E D : List (Edge F)} {a b c o : ℕ}

variable (S : Slide E a i)

theorem Slide.changed (b) {e : Edge F} (m : e ∈ shade E i) :
    Walk (S.fold b) (move a S.target e.src)
      ((changeAt a S.unit e.src)⁻¹ * e.label * changeAt a S.unit e.dst)
      (move a S.target e.dst) := by
  by_cases d : e = S.edge
  · rw [d,S.cancel,S.ends]
    exact .start _
  obtain ⟨k,c⟩ := shade_iff.mp m
  have t := Walk.step (S.kept b k d)
  rw [Slide.rewriteEdge,dite_eq_left c] at t
  exact t

theorem Slide.route (v : a ≠ b) (h : Walk (shade E i) a 1 b) (u : ℕ) :
    Walk (S.fold b) (move a b u) (changeAt a S.unit u) (move a S.target u) := by
  by_cases d : u = a
  · subst u
    have t := h.back.change _ _ (fun e m => S.changed b m)
    simpa [move,changeAt,Ne.symm v] using t
  simp only [move,changeAt,ite_eq_right d]
  exact .start _

theorem Slide.carry (v : a ≠ b) (h : Walk (shade E i) a 1 b) {e : Edge F} (m : e ∈ E) :
    Walk (S.fold b) (move a b e.src) e.label (move a b e.dst) := by
  by_cases d : e.color = i
  · have t := S.changed b (shade_iff.mpr ⟨m,d⟩)
    have j := ((S.route v h e.src).join t).join (S.route v h e.dst).back
    simpa only [← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] using j
  have t := Walk.step (S.kept b m (fun u => d ((congrArg Edge.color u).trans S.color)))
  rw [Slide.rewriteEdge,dite_eq_right d] at t
  exact t

theorem Slide.walk (v : a ≠ b) (h : Walk (shade E i) a 1 b) {u w : ℕ} (p : Walk E u x w) :
    Walk (S.fold b) (move a b u) x (move a b w) :=
  p.transfer _ (fun _ m => S.carry v h m)

theorem Slide.budget (v : a ≠ b) (h : Walk (shade E i) a 1 b) {n : ℕ} (d : Budget E n) :
    Budget (S.fold b) n := by
  obtain ⟨w,V,t,l,k⟩ := d
  refine ⟨move a b w,V.erase a,fun x => S.walk v h (t x),?_,?_⟩
  · intro u e
    obtain ⟨r,z⟩ := Finset.mem_erase.mp e
    obtain ⟨g,p⟩ := l u z
    exact ⟨g,by simpa only [move,ite_eq_right r] using S.walk v h p⟩
  rw [S.shorter]
  by_cases r : a ∈ V
  · rw [Finset.card_erase_of_mem r];omega
  rw [Finset.erase_eq_of_notMem r];omega

theorem stabilize {E : List (Edge F)} {n : ℕ} (d : Budget E n) : ∃ D : List (Edge F), Budget D n ∧ Stable D := by
  by_cases m : Stable E
  · exact ⟨_,d,m⟩
  unfold Stable at m
  push Not at m
  obtain ⟨i,a,b,h,v⟩ := m
  obtain ⟨S⟩ := slide_exists h v
  exact stabilize (S.budget v h d)
termination_by E.length
decreasing_by have := S.shorter b;omega

end Folding

end Jones.Arborescent.Pillow.Geometry.Reduced
