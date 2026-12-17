import ArborescentTopology.VerticalProduct

/-!
# Counting homomorphisms to SL(2,5) detects the number of free factors
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Reduced Five

variable {G H : Type} [Group G] [Group H]

def multiplicity := Nat.card (Group5 →* Group5)

theorem multiple : 2 ≤ multiplicity := by
  have : Finite (Group5 →* Group5) :=
    Finite.of_injective (fun f : Group5 →* Group5 => (f : Group5 → Group5))
      (by intro a b h;exact MonoidHom.ext (congrFun h))
  have p : 0 < multiplicity := Nat.card_pos
  have q : multiplicity ≠ 1 := by
    intro h
    have := (Nat.card_eq_one_iff_unique.mp h).1
    have e : MonoidHom.id Group5 = 1 := Subsingleton.elim _ _
    have j (a : Group5) : a = 1 := DFunLike.congr_fun e a
    have : Subsingleton Group5 := ⟨fun a b => (j a).trans (j b).symm⟩
    have h' : Nat.card Group5 = 1 := Nat.card_unique
    rw [Five.order] at h'
    contradiction
  omega

theorem hom_count (e : G ≃* H) : Nat.card (G →* Group5) = Nat.card (H →* Group5) := by
  apply Nat.card_congr
  exact ⟨fun f => f.comp e.symm.toMonoidHom, fun g => g.comp e.toMonoidHom,
    fun f => MonoidHom.ext fun x => by simp, fun f => MonoidHom.ext fun x => by simp⟩

variable {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]

def count {W : Type} [TopologicalSpace W] (x : W) := Nat.card (FundamentalGroup W x →* Group5)

theorem count_move [CompactSpace W] [T2Space W] [T2Space X] (e : W ≃ₜ X) (x : W) :
    count x = count (e x) := by
  obtain ⟨f⟩ := Alexander.loop_equivalence e x
  exact hom_count f

theorem count_paths [PathConnectedSpace W] (x y : W) : count x = count y :=
  hom_count (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y)

theorem count_simple [SimplyConnectedSpace W] (x : W) : count x = 1 := by
  have : Subsingleton (FundamentalGroup W x →* Group5) := by
    refine ⟨fun f g => MonoidHom.ext fun a => ?_⟩
    rw [Subsingleton.elim a 1,map_one,map_one]
  exact Nat.card_unique

/-- Recognition by the restrictions and, only in the positive case,
an exact count of representations at every basepoint. -/
def Recognizes (W : Type) [TopologicalSpace W] (P : Prop) (n : ℕ) :=
  (RestrictedLoops W ↔ P) ∧ (P → ∀ x : W, count x = multiplicity ^ n)

variable {P Q : Prop} {m n : ℕ}

theorem Recognizes.move [CompactSpace X] [T2Space X] [T2Space W]
    (h : Recognizes W P n) (e : X ≃ₜ W) : Recognizes X P n := by
  refine ⟨⟨fun t => h.1.mp (t.move e.symm),fun p => (h.1.mpr p).move e⟩,?_⟩
  exact fun p x => (count_move e x).trans (h.2 p _)

theorem Recognizes.simple [SimplyConnectedSpace W] : Recognizes W True 0 :=
  ⟨iff_true_intro fun x => finite_restrictions _,fun _ x => by rw [count_simple,pow_zero]⟩

theorem Recognizes.join [PathConnectedSpace W] [PathConnectedSpace X] [PathConnectedSpace Y]
    {x : X} {y : Y} {w : W}
    (j : FreeJoin (FundamentalGroup X x) (FundamentalGroup Y y) (FundamentalGroup W w))
    (p : Recognizes X P m) (q : Recognizes Y Q n) : Recognizes W (P ∧ Q) (m+n) := by
  constructor
  · rw [← p.1,← q.1]
    constructor
    · intro h
      obtain ⟨a,b⟩ := j.restrictions.mp (h w)
      exact ⟨restricted_point a,restricted_point b⟩
    exact fun h => restricted_point (j.restrictions.mpr ⟨h.1 x,h.2 y⟩)
  rintro ⟨a,b⟩ v
  have d : count w = count x * count y := j.count _
  rw [count_paths v w,d,p.2 a x,q.2 b y,pow_add]

end Jones.Arborescent.Pillow.Geometry.Holonomy
