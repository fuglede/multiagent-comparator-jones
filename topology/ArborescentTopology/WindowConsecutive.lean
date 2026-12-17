import ArborescentTopology.WindowBetween

/-!
# The gathered arc has one consecutive run in every sublink containing it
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

variable {W V : Set (Index N)} {a : Cell N} {c f : Cell N → Bool} {L : List (Cell N)}

variable {x y z : Cross P S × Bool} {r : ℝ} {a₁ a₂ a₃ : ℤ}

def legOf (x : Cross P S × Bool) :=
  sides (fun a : Cross P S => forward P a.val) x

theorem OnStrand.both (h : OnStrand W b) (u : b ∈ S) (x : CoreCross P W × Bool) :
    BothIn W (legOf (strandMap (h.includeAt P u) x)) := ⟨x.1.prop.1,x.1.prop.2.1⟩

theorem OnStrand.leg (h : OnStrand W b) (u : b ∈ S) (x : Cross P S × Bool) :
    x ∈ Set.range (strandMap (h.includeAt P u)) ↔ BothIn W (legOf x) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact h.both u y
  intro t
  obtain ⟨a,e⟩ := (h.range u x.1).mpr t
  exact ⟨(a,x.2),Prod.ext e rfl⟩

variable [NeZero N] {D : ℝ} {h : OnStrand (window i r) b}

theorem core_position (h : OnStrand (window i r) b) (x : CoreCross P (window i r) × Bool) :
    ∃ D, ∀ (S : Set Bool) (u : b ∈ S),
      PositionIn i r (legOf (strandMap (h.includeAt P u) x)) D := by
  obtain ⟨D,t⟩ := (h.both (mem_singleton _) x).position
  exact ⟨D,fun _ _ => t⟩

theorem Gathered.consecutive (g : Gathered (window i r) P) (p : Generic P) (v : 1 < N)
    (w : r + width N < 1) (h : OnStrand (window i r) b)
    (a : Nonempty (CoreCross P (window i r))) : ∃ y, CoreRun h P y := by
  choose t l using (core_position (P:=P) h)
  have f (x) : t x ∈ Ioo (-1:ℝ) 1 := (l x _ (mem_singleton _)).bound w
  have e (x) : h.core P x = shift (loc i) (t x) := (l x _ (mem_singleton _)).value
  obtain ⟨y,m⟩ := Finite.exists_max t
  refine ⟨y,fun S u => run_between (marks_inj v p S) (h.injective _ u)
    (h.include_eq _ u) e m (fun x => by linarith [(f y).2,(f x).1]) ?_⟩
  intro x k c j d
  exact (h.leg u j).mpr (g.interval p (h.both u x) (h.both u y) (l x S u) (l y S u) c d)

theorem sealed_windows (v : 1 < N) : SealedWindows v := by
  intro i r _ w
  have t : OnStrand (window i r) i.1 := fun _ h => window_component h
  exact t.sealed v fun _ p g => g.consecutive p v w t

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
