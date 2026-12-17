import ArborescentTopology.TraversalGaps

/-!
# Relating the strands of a drawing to the upper and lower visits
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

open LocalCrossing

variable {K : Set RoundThree} {n : ℕ} {D : Crossings K n} {e : Angle ≃ₜ K}
variable {U : Strands α K} {π : Equiv.Perm (Visit n)}

def Strands.crosses {A : Set X} (V : Strands α A) (p : X → Y) :=
  ∀ i, p (V.run i false half) = p (V.run i true half)

def Strands.line (U : Strands α K) (i : α) (b : Bool) (t : I) : K := ⟨_,U.lands i b t⟩

theorem Strands.centers (U : Strands α K) (i j b c) (a : U.line i b half = U.line j c half) :
    i = j ∧ b = c := (U.hits _ _ _ _ _ (congrArg Subtype.val a)).2

structure Reading (U : Strands α K) (D : Crossings K n) (e : Angle ≃ₜ K) where
  number : α ≃ Fin n
  swap : α → Bool
  way : α → Bool → Bool
  matchAt : ∀ i b, U.line i b half = D.atVisit (number i,b ^^ swap i)
  direct : ∀ i b, Ordered e (U.line i b ∘ orient (way i b))

theorem reading [Finite α] (c : Nat.card α = n) (a : U.crosses view)
    (D : Crossings K n) (e : Angle ≃ₜ K) : Nonempty (Reading U D e) := by
  have pick (i : α) : ∃ j r, ∀ b : Bool, U.line i b half = D.atVisit (j,b ^^ r) := by
    rcases D.pair (U.line i false half) (U.line i true half) (a i) with h|⟨j,h⟩
    · exact (Bool.false_ne_true (U.centers i i _ _ h).2).elim
    rcases h with h|h
    · exact ⟨j,false,by rintro (_|_);exact h.1;exact h.2⟩
    exact ⟨j,true,by rintro (_|_);exact h.1;exact h.2⟩
  choose v r h using pick
  have t (i) : U.line i (r i) half = D.hi (v i) := by
    rw [h,Bool.xor_self]
    rfl
  have u : Function.Injective v := fun i j l =>
    (U.centers i j _ _ ((t i).trans ((congrArg D.hi l).trans (t j).symm))).1
  let V := Equiv.ofBijective v
    ⟨u,(Finite.injective_iff_surjective_of_equiv (Finite.equivFinOfCardEq c)).mp u⟩
  have orientable (i b) : ∃ r, Ordered e (U.line i b ∘ orient r) :=
    order e ((U.continuous i b).subtype_mk _) (fun _ _ l => U.injective i b (congrArg Subtype.val l))
  choose d k using orientable
  exact ⟨V,r,d,h,k⟩

namespace Reading

variable (R : Reading U D e)

def visit (i : α) (b : Bool) : Visit n := (R.number i,b ^^ R.swap i)

theorem onto : Function.Surjective R.visit.uncurry := by
  rintro ⟨j,c⟩
  obtain ⟨i,rfl⟩ := R.number.surjective j
  exact ⟨(i,c ^^ R.swap i),Prod.ext rfl (show ((c ^^ R.swap i) ^^ R.swap i) = c by simp)⟩

theorem center (i b) :
    (e (D.index e (R.visit i b))).val = U.run i b half := by
  rw [Crossings.index,Function.comp_apply,Homeomorph.apply_symm_apply,visit,← R.matchAt]
  rfl

theorem cut_iff (R : Reading U D e) (x : K) :
    x.val ∈ U.cut ↔ ∀ v, e.symm x ≠ D.index e v := by
  constructor
  · intro l v h
    obtain ⟨⟨i,b⟩,rfl⟩ := R.onto v
    exact l.2 i b ((congrArg Subtype.val (e.symm_apply_eq.mp h)).trans (R.center i b))
  intro l
  exact ⟨x.prop,fun i b h => l (R.visit i b)
    (e.symm_apply_eq.mpr (Subtype.ext (h.trans (R.center i b).symm)))⟩

end Reading

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
