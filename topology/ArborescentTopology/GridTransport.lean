import ArborescentTopology.GridRules

/-!
# From adjacent comparisons to endpoint comparisons for arbitrary continuous isotopies
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

variable {s : Axis} {C : Index N → Space} {ρ : ℝ} {n : ℕ} {k l : Index N}

variable [NeZero N] {v : 1 < N} {F : I → Source → Space}

omit [NeZero N] in
theorem Slides.endpoints (t : Slides C ρ i P Q) : Around C ρ P ∧ Around C ρ Q := by
  induction t with
  | one p q => exact ⟨p,q⟩
  | append _ _ u w => exact ⟨u.1,w.2⟩

theorem Slides.compare (t : Slides C ρ i P Q) (b : 0 < ρ) (r : NestedAt C ρ i n)
    (a : SwitchRule v n) (e : PlaneRule v n) :
    Connects n (diagram v t.endpoints.1.1) (diagram v t.endpoints.2.1) := by
  induction t with
  | @one P Q s p q h w =>
    by_cases f : s = Axis.z
    · subst s
      exact h.height_compare a b r p q
    rcases (Passed P Q i s).eq_empty_or_nonempty with m|⟨j,l⟩
    · have u := h.unchanged p.1 q.1 m
      have g : Parallel P Q := ⟨u .x,u .y⟩
      exact g.connects v p.1 q.1 (u .z)
    exact e P Q C ρ i b r p q s f h j (w.eq_singleton_of_mem l)
  | append _ _ u w => exact Compare.trans u w

omit [NeZero N] in
theorem Steps.generic (t : Steps n P Q) : Generic P ∧ Generic Q := by
  induction t with
  | start p => exact ⟨p,p⟩
  | change h => exact ⟨h.1,h.2.1⟩
  | flip _ u => exact u.symm
  | append _ _ u w => exact ⟨u.1,w.2⟩

theorem Steps.networks (t : Steps n P Q) (a : SwitchRule v n) (e : PlaneRule v n) :
    Connects n (diagram v t.generic.1) (diagram v t.generic.2) := by
  induction t with
  | start p => exact .localChange (fun _ _ => .refl _)
  | change h =>
    obtain ⟨C,ρ,b,r,t⟩ := h.slides
    exact t.compare b r a e
  | flip _ u => exact Compare.symm u
  | append _ _ u w => exact Compare.trans u w

def Reads (G : Source → Space) (D : PairData) :=
  ∀ ε > (0:ℝ), ∃ m : ℕ, ∀ (N : ℕ) [NeZero N], m ≤ N → ∀ v : 1 < N,
    ∃ (P : Index N → Space) (p : Samples G ε P), LocalChange D (diagram v p.1)

theorem Embedded.connects (h : Embedded F) (n)
    (a : ∀ (N : ℕ) [NeZero N] (v : 1 < N), SwitchRule v n)
    (e : ∀ (N : ℕ) [NeZero N] (v : 1 < N), PlaneRule v n)
    {D E : PairData} (p : Reads (F 0) D) (q : Reads (F 1) E) : Connects n D E := by
  obtain ⟨ε,m,t,w⟩ := h.approximate n
  obtain ⟨l,u⟩ := p ε t
  obtain ⟨r,z⟩ := q ε t
  let N := m+l+r+2
  have v : 1 < N := by unfold N;omega
  have : NeZero N := ⟨by omega⟩
  obtain ⟨P,j,x⟩ := u N (by unfold N;omega) v
  obtain ⟨Q,k,y⟩ := z N (by unfold N;omega) v
  have s := w N (by unfold N;omega) P Q j k
  exact Compare.trans (k:=0) (F:=fun _ => D) (G:=fun _ => diagram v j.1)
    (.localChange (fun _ _ => x)) (Compare.trans (s.networks (a _ v) (e _ v))
      (.localChange (fun _ _ => y.symm)))

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
