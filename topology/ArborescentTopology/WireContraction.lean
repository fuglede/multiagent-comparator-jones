import ArborescentTopology.WireLabels

/-!
# Eliminating all wires by the elementary edge moves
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

open Sum

variable {ι κ μ ν : Type}

variable {A B : List (Gate ι)} {r : ι → κ} {a b : ι}

def Gate.real : Gate ι → Bool
  | .wire .. => false
  | .crossing .. => true

def crossingsOnly (A : List (Gate ι)) := A.filter Gate.real

theorem crossingsOnly_map (A : List (Gate ι)) (r : ι → κ) :
    crossingsOnly (A.map (Gate.map r)) = (crossingsOnly A).map (Gate.map r) := by
  induction A with
  | nil => rfl
  | cons g A ih =>
    unfold crossingsOnly at *
    cases g <;> simp [List.filter_cons,Gate.map,Gate.real,ih]

theorem move_identify [Fintype ι] (k : r a = r b) (A : List (Gate ι)) :
    ∃ (μ : Type) (_ : Fintype μ) (e : ι → μ) (t : μ → κ), Function.Surjective e ∧
      e a = e b ∧ t ∘ e = r ∧ Move (network ι (.wire a b :: A))
        (network μ (A.map (Gate.map e))) := by
  by_cases q : a = b
  · subst b
    refine ⟨ι,inferInstance,id,r,Function.surjective_id,rfl,rfl,?_⟩
    rw [show Gate.map (id : ι → ι) = id from funext Gate.map_id,List.map_id]
    exact .unit _ _
  let m := fun _ : Fin 1 => b
  let T := Subtype (Outside m)
  let u : T := ⟨a,fun _ => Ne.symm q⟩
  let d : T ⊕ Fin 1 ≃ ι := named (m:=m) (fun _ _ _ => Subsingleton.elim _ _)
  let e := Part.bind u ∘ d.symm
  have fa : d.symm a = inl u := d.symm_apply_eq.mpr rfl
  have fb : d.symm b = inr 0 := d.symm_apply_eq.mpr rfl
  refine ⟨T,inferInstance,e,r ∘ Subtype.val,?_,?_,?_,?_⟩
  · intro y
    exact ⟨d (inl y),by rw [show e _ = _ from Function.comp_apply ..,d.symm_apply_apply];rfl⟩
  · simp only [e,Function.comp_apply,fa,fb]
    rfl
  · funext y
    obtain ⟨v,rfl⟩ := d.surjective y
    simp only [e,Function.comp_apply,d.symm_apply_apply]
    cases v
    · rfl
    exact k
  refine .trans (.rename d.symm ?_) (.trans (.tieEdge u (A.map (Gate.map d.symm))) ?_)
  · simp only [List.map_cons,Gate.map,fa,fb]
    exact .refl _
  rw [collapse,map_comp]
  exact .refl _

variable [Fintype ι] [Fintype κ]

theorem WireLabels.reduce_aux (w : WireLabels A r) (B : List (Gate ι)) :
    Move (network ι (A ++ B)) (network κ ((crossingsOnly A ++ B).map (Gate.map r))) := by
  induction hn : A.length generalizing ι with
  | zero =>
    have t := List.eq_nil_of_length_eq_zero hn
    subst A
    have j : Function.Injective r := fun {x y} => w.exact_fibers id (Tied.nil _) x y
    exact Move.rename (Equiv.ofBijective r ⟨j,w.onto⟩) (.refl _)
  | succ n ih =>
    cases A with
    | nil => simp at hn
    | cons g A =>
      have l := Nat.succ.inj hn
      cases g with
      | wire x y =>
        obtain ⟨μ,h,e,t,s,p,f,m⟩ := move_identify (Tied.wire_cons.mp w.tied).1 (A ++ B)
        have u := ih (w.drop s p f) (B.map (Gate.map e)) (by rw [List.length_map,l])
        rw [crossingsOnly_map,← List.map_append,← List.map_append,map_comp,f] at u
        exact .trans m u
      | crossing z a b c d =>
        have v : WireLabels A r := ⟨w.onto,Tied.cross_cons.mp w.tied,
          fun g p => w.exact_fibers g (Tied.cross_cons.mpr p)⟩
        have t := ih v (.crossing z a b c d :: B) l
        exact .trans (.permute List.perm_middle.symm)
          (.trans t (.permute (List.perm_middle.map _)))

theorem WireLabels.reduce (w : WireLabels A r) :
    Move (network ι A) (network κ ((crossingsOnly A).map (Gate.map r))) := by
  simpa only [List.append_nil] using w.reduce_aux []

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
