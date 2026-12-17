import ArborescentTopology.CableSpacing

/-!
# The real times of the doubled visits and the inserted twists
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

variable {n m : ℕ}

open Patch CircuitOrder

open Cabling Cabling.Twists

variable {R : Route n} {u : Visit n → ℝ} {a d r : ℝ} {c : Fin (m+1) → ℝ}

variable {i j : Visit n} {b e : Bool}

structure Timing (R : Route n) (u : Visit n → ℝ) (r : ℝ)
    (c : Fin (m+1) → ℝ) (a d : ℝ) : Prop where
  clock : Clock R u a
  space : Apart u r 0 a
  fits : Fits r c a d

theorem Clock.timing (p : Clock R u a) (l : 0 ≤ a) (w : a < d) (y : d ≤ 2)
    (t : StrictMono c) (k : ∀ i, c i ∈ Ioo a d) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Timing R u r c a d := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_apart p.inside),
    mem_nhdsWithin_of_mem_nhds (eventually_apart k),self_mem_nhdsWithin] with r h g j
  exact ⟨p,h,⟨⟨j,fun _ => l.trans_lt (g.left _),fun _ => (g.right _).trans_le y,
    fun _ _ z => g.split _ _ (t z)⟩,l,y,w,g.left,g.right⟩⟩

def meetAt (u : Visit n → ℝ) (r : ℝ) (i : Visit n) (b : Bool) := u i + sign b*r

def instant (u : Visit n → ℝ) (r : ℝ) (c : Fin (m+1) → ℝ) : Step n m → ℝ
  | inl (i,b) => meetAt u r i b
  | inr j => c j

theorem Timing.meet (p : Timing R u r c a d) (i : Visit n) (b : Bool) :
    meetAt u r i b ∈ Ioo (0:ℝ) a := by
  cases b <;> simp [meetAt,sign] <;> constructor <;>
    linarith [p.fits.pos,p.space.left i,p.space.right i]

theorem Timing.le (p : Timing R u r c a d) (h : u i ≤ u j) (b) :
    meetAt u r i false ≤ meetAt u r j b ∧ meetAt u r i b ≤ meetAt u r j true := by
  cases b <;> simp [meetAt,sign] <;> constructor <;> linarith [p.fits.pos]

theorem Timing.lt (p : Timing R u r c a d) (h : u i < u j) (b e) :
    meetAt u r i b < meetAt u r j e := by
  cases b <;> cases e <;> simp [meetAt,sign] <;> linarith [p.space.split i j h,p.fits.pos]

theorem Timing.increase (p : Timing R u r c a d) : StrictMono c := by
  intro i j h
  linarith [p.fits.gap i j h,p.fits.pos]

theorem Timing.zone (p : Timing R u r c a d) (j : Fin (m+1)) :
    c j ∈ Ioo a d := by
  constructor <;> linarith [p.fits.start_in j,p.fits.finish j,p.fits.pos]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
