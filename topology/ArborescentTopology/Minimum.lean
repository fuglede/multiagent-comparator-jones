import ArborescentTopology.Spherical

/-!
# Minimum transverse crossing counts and the shortened closed pieces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Three Redraw

/-- Minimize over the whole ambient isotopy class. We only use this
natural number on knots admitting a regular projection. -/
def crossings (K : Set RoundThree) := sInf {n | HasProjection K n}

theorem HasProjection.minimum {K : Set RoundThree} {n} (h : HasProjection K n) :
    HasProjection K (crossings K) :=
  Nat.sInf_mem (s := {n | HasProjection K n}) ⟨_, h⟩

theorem HasProjection.bound {K : Set RoundThree} {n} (h : HasProjection K n) :
    crossings K ≤ n := Nat.sInf_le h

theorem crossings_congr {K L : Set RoundThree} (h : Ambient K L) :
    crossings K = crossings L := by
  have e : {n | HasProjection K n} = {n | HasProjection L n} := by
    ext n
    exact ⟨fun a => a.pre h.symm, fun a => a.pre h⟩
  rw [crossings, crossings, e]

theorem minimum {K : Set RoundThree} (P : Diagram.Presentation K) :
    HasProjection K (crossings K) ∧ crossings K ≤ P.left.count + P.right.count :=
  ⟨(presented_projection P).minimum, (presented_projection P).bound⟩

theorem closed_bound {K : Set RoundThree} {S : Set Model} {c : ℤ} (a : ClosedDraw S c)
    (h : Ambient K (Three.round '' S)) :
    ∃ n : ℕ, (n:ℤ) = c ∧ HasProjection K n ∧ (crossings K:ℤ) ≤ c := by
  obtain ⟨P, e⟩ := a.presentation h
  have p := presented_projection P
  have d := p.bound
  exact ⟨_, by simpa only [Nat.cast_add] using e, p, by omega⟩

open Jones.Arborescent.Tree

def projected : Presentation → Set Model → ℤ → Prop
  | .sum p q, S, n =>
    ∃ (A B : Set Ball) (i j : ℤ), Collared A ∧ Collared B ∧
      Ambient S (numerator (join A B) (slope ⟨0,1⟩)) ∧
      projected p (numerator A (slope ⟨0,1⟩)) i ∧
      projected q (numerator B (slope ⟨0,1⟩)) j ∧ n = i+j
  | _, S, c => ∃ n : ℕ, (n:ℤ) = c ∧ HasProjection (Three.round '' S) n

theorem ambient_refl {X : Type} [TopologicalSpace X] (S : Set X) : Ambient S S :=
  ⟨⟨fun _ => Homeomorph.refl X, continuous_snd, continuous_snd⟩,
    fun _ => rfl, Set.image_id S⟩

theorem project_pieces {z : Presentation} {S : Set Model} {c : ℤ} (h : Pieces z S c) :
    projected z S c := by
  induction z generalizing S c with
  | empty | single | split =>
    obtain ⟨n, e, p, _⟩ := closed_bound h (ambient_refl _)
    exact ⟨n, e, p⟩
  | sum p q l r =>
    obtain ⟨A,B,i,j,a,b,k,u,v,t⟩ := h
    exact ⟨A,B,i,j,a,b,k,l u,r v,t⟩

theorem reductions_nonnegative {z : Presentation} {S : Set Model} {c : ℤ} (h : projected z S c) :
    0 ≤ c := by
  induction z generalizing S c with
  | empty | single | split =>
    obtain ⟨n, rfl, _⟩ := h
    exact Int.natCast_nonneg _
  | sum p q l r =>
    obtain ⟨A,B,i,j,_,_,_,u,v,rfl⟩ := h
    exact add_nonneg (l u) (r v)

end Jones.Arborescent.Pillow.Geometry.Screen
