import ArborescentTopology.GridNetwork

/-!
# Realizing arbitrary lists of crossing resolutions, including deleted sites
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

open Screen.Bracket Screen.Bracket.Model

variable {α β ι : Type} {S : Set Bool} {b : Bool} {g : α → Source} {π τ : Equiv.Perm α}

def resolve (c : β → Bool) : List β → List Bool → β → Bool
  | [],_ => c
  | _::_,[] => c
  | y::l,b::s => Function.update (resolve c l s) y b

theorem resolve_off (c : β → Bool) (L : List β) (s : List Bool) {y : β} (p : y ∉ L) :
    resolve c L s y = c y := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      rw [List.mem_cons,not_or] at p
      rw [resolve,Function.update_of_ne p.1,ih _ p.2]

theorem gate_list (l : α → Site ι) {f : α → β} (p : Function.Injective f)
    (c : β → Bool) (L : List β) (A : List α) (a : A.Nodup) :
    ∃ (R : List (Option (Site ι))) (B : List (Gate ι)), R.length = L.length ∧
      ∀ s : List Bool, s.length = L.length →
        (A.map fun i => gateAt (l i) (resolve c L s (f i))).Perm (switches R s ++ B) := by
  induction L generalizing A with
  | nil =>
    exact ⟨[],A.map (fun i => gateAt (l i) (c (f i))),rfl,fun _ _ => List.Perm.refl _⟩
  | cons y L ih =>
    by_cases q : ∃ i ∈ A, f i = y
    · obtain ⟨i,u,rfl⟩ := q
      obtain ⟨R,B,k,t⟩ := ih (A.erase i) (a.erase i)
      refine ⟨some (l i)::R,B,by simp [k],?_⟩
      rintro (_|⟨b,s⟩) h
      · simp at h
      apply List.Perm.trans ((List.perm_cons_erase u).map _)
      simp only [List.map_cons,resolve,Function.update_self,switches,List.cons_append]
      refine List.Perm.cons _ (List.Perm.trans (List.Perm.of_eq ?_) (t s (by simpa using h)))
      apply List.map_congr_left
      intro j m
      rw [Function.update_of_ne (p.ne (a.mem_erase_iff.mp m).1)]
    obtain ⟨R,B,k,t⟩ := ih A a
    refine ⟨none::R,B,by simp [k],?_⟩
    rintro (_|⟨b,s⟩) h
    · simp at h
    rw [switches]
    refine List.Perm.trans (List.Perm.of_eq ?_) (t s (by simpa using h))
    apply List.map_congr_left
    intro j m
    rw [resolve,Function.update_of_ne (show f j ≠ y from fun e => q ⟨j,m,e⟩)]

theorem network_permute [Fintype ι] {A B : List (Gate ι)} (p : A.Perm B) :
    Move (network _ A) (network _ B) := by
  refine Move.rename (Equiv.refl _) ?_
  have h : Gate.map (Equiv.refl ι) = id := by funext g;cases g <;> rfl
  rwa [h,List.map_id]

theorem gauss_switches [Fintype α] (S : Set Bool) (z : α × Bool → Source)
    {f : α → β} (p : Function.Injective f) (c : β → Bool) (L : List β) :
    ReadsCube L.length (fun s => gauss S z (fun a => resolve c L s (f a))) := by
  obtain ⟨R,B,k,t⟩ := gate_list (sites S z) p c L _
    (List.nodup_ofFn_ofInjective (Fintype.equivFin α).symm.injective)
  refine ⟨Edges S z,edgeFintype S z,R,B,k,?_⟩
  intro s h
  have v := t s h
  rw [List.map_ofFn] at v
  exact network_permute v

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
