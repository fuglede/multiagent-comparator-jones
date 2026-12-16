import ArborescentTopology.CyclicExterior

/-!
# Changing representatives of integral periods lifts over a homeomorphism
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {c : Cochain X ℤ} {d : Cochain Y ℤ}

def relabel (c : Cochain X ℤ) (d : Cochain Y ℤ) (f : X → Y) (u : ℤ ≃+ ℤ) (g : X → ℤ)
    (p : Sheet c) : Sheet d := ⟨f p.base,u p.label + g p.base⟩

theorem relabel_continuous (h : Closed c) {f : X → Y} (k : Continuous f)
    {u : ℤ ≃+ ℤ} {g : X → ℤ} (e : Potential (pull d f - change u.toAddMonoidHom c) g) :
    Continuous (relabel c d f u g) := by
  refine Sheet.continuous (k.comp Sheet.base_continuous) ?_
  have t := Sheet.potential h (continuous_id (X := Sheet c))
  intro p
  exact ((t p).map u.toAddMonoidHom).add (e.pullback Sheet.base_continuous p) |>
    fun z => by
      change PotentialAt (change u.toAddMonoidHom (pull c Sheet.base) +
        pull (pull d f - change u.toAddMonoidHom c) Sheet.base) _ _ at z
      rw [show change u.toAddMonoidHom (pull c Sheet.base) +
        pull (pull d f - change u.toAddMonoidHom c) Sheet.base =
        pull d (f ∘ Sheet.base (c := c)) by
          funext x y;simp [pull,change]] at z
      exact z

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem relabel_bijective (c : Cochain X ℤ) (d : Cochain Y ℤ) {f : X → Y}
    (j : Function.Bijective f) (u : ℤ ≃+ ℤ) (g : X → ℤ) :
    Function.Bijective (relabel c d f u g) := by
  constructor
  · rintro ⟨x,n⟩ ⟨y,m⟩ e
    obtain ⟨h,k⟩ := Sheet.mk.inj e
    obtain rfl : x = y := j.1 h
    obtain rfl : n = m := u.injective (add_right_cancel k)
    rfl
  rintro ⟨y,m⟩
  obtain ⟨x,rfl⟩ := j.2 y
  exact ⟨⟨x,u.symm (m-g x)⟩,by simp [relabel]⟩

theorem compare (h : Closed c) (k : Closed d) (f : X ≃ₜ Y) (u : ℤ ≃+ ℤ)
    (e : Exact (pull d f - change u.toAddMonoidHom c)) :
    ∃ F : Sheet c ≃ₜ Sheet d, Sheet.base ∘ F = f ∘ Sheet.base ∧
      ∀ p n, F (move n p) = move (u n) (F p) := by
  obtain ⟨g,b⟩ := e
  let a := Equiv.ofBijective _ (relabel_bijective c d f.bijective u g)
  have t : Continuous a := relabel_continuous h f.continuous b
  have s : IsLocalHomeomorph (Sheet.base ∘ a) :=
    f.isLocalHomeomorph.comp (Sheet.cover h).isLocalHomeomorph
  refine ⟨a.toHomeomorphOfContinuousOpen t
    (s.of_comp (Sheet.cover k).isLocalHomeomorph t).isOpenMap,rfl,fun p n => ?_⟩
  change relabel c d f u g (move n p) = move (u n) (relabel c d f u g p)
  simp [relabel,move,add_right_comm]

theorem same (h : Closed c) {b : Cochain X ℤ} (k : Closed b) (e : Exact (b-c)) :
    ∃ F : Sheet c ≃ₜ Sheet b, Sheet.base ∘ F = Sheet.base ∧
      ∀ p n, F (move n p) = move n (F p) :=
  compare h k (Homeomorph.refl _) (AddEquiv.refl _) e

end Jones.Arborescent.Pillow.Geometry.Alexander
