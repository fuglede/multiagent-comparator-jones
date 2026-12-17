import ArborescentTopology.DifferenceCubes

/-!
# Finite differences for link diagrams and either component separately
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

variable {α : Type}

variable {ι κ : Type}

variable {f g : ℝ → ℝ} {a b : ℤ → ℤ}

variable {u v w : ℝ → ℝ} {k r : ℕ}

variable {F G H : List Bool → ℝ → ℝ}

theorem Near.of_eq (p : ∀ x : ℝ, x ≠ 0 → g x = f x) : Near f g :=
  ⟨_,(Order.start Laurent.one).van,one_ne_zero,fun x t _ => p x t⟩

theorem Filtered.scale (p : Filtered r k F) (a : Van n f) :
    Filtered (r+n) k (fun l x => F l x * f x) := p.mul (.const a k)

def switches : List (Option (Site ι)) → List Bool → List (Gate ι)
  | [],_ => []
  | _::_,[] => []
  | none::L,_::l => switches L l
  | some p::L,b::l => (if b then p.over else p.under) :: switches L l

variable [Fintype ι]

def sample (L : List (Option (Site ι))) (A : List (Gate ι)) : Cube :=
  fun l => value (switches L l ++ A)

theorem sample_gate (L : List (Option (Site ι))) (A : List (Gate ι)) (w : Gate ι) (l : List Bool)
    (t : x ≠ 0) : sample L (w::A) l x = value (w :: switches L l ++ A) x := by
  apply permute _ t
  exact List.perm_middle

theorem sample_difference (L : List (Option (Site ι))) (A : List (Gate ι)) (p : Site ι)
    (l : List Bool) (t : x ≠ 0) :
    change (sample (some p::L) A) l x =
      (sample L (p.along A) l x - sample L (p.across A) l x * delta x) * (x-x⁻¹) := by
  have move (a b : Gate ι) :
      sample L (a::b::A) l x = value (a :: b :: (switches L l ++ A)) x := by
    rw [sample_gate _ _ _ _ t]
    exact permute (List.perm_middle.cons a) t
  have r := move (.wire p.a p.v) (.wire p.b p.u)
  have w := move (.wire p.a p.b) (.wire p.u p.v)
  unfold Site.along Site.across
  rw [r,w]
  change value (p.over :: (switches L l ++ A)) x - value (p.under :: (switches L l ++ A)) x = _
  rw [positive _ _ t,negative _ _ t]
  unfold Site.along Site.across delta
  ring

theorem filtered_sample (L : List (Option (Site ι))) (A : List (Gate ι)) :
    Filtered 0 L.length (sample L A) := by
  induction L generalizing A with
  | nil => exact (Order.start (laurent A)).van
  | cons p L ih =>
    cases p with
    | none =>
      refine ⟨fun _ => ih _,?_⟩
      exact (Filtered.zero _ _).congr fun l _ => Near.of_eq (by simp [change,sample,switches])
    | some p =>
      constructor
      · intro b
        exact (ih ((if b then p.over else p.under)::A)).congr (fun l _ =>
          Near.of_eq fun _ t => (sample_gate _ _ _ _ t).symm)
      refine (((ih (p.along A)).sub ((ih (p.across A)).scale (Order.start Laurent.delta).van)).scale
        Order.step.van).congr ?_
      exact fun _ _ => Near.of_eq fun _ t => sample_difference _ _ _ _ t

def ReadsCube (k : ℕ) (D : List Bool → Network) :=
  ∃ (ι : Type) (_ : Fintype ι) (L : List (Option (Site ι))) (A : List (Gate ι)),
    L.length = k ∧ ∀ l : List Bool, l.length = k → Move (D l) (network _ (switches L l ++ A))

theorem ReadsCube.filtered {D : List Bool → Network} (p : ReadsCube k D) :
    Filtered 0 k (fun l => (D l).value) := by
  obtain ⟨ι,w,L,A,rfl,h⟩ := p
  exact (filtered_sample L A).congr fun l t => Near.of_eq fun _ v => (h l t).value v

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
