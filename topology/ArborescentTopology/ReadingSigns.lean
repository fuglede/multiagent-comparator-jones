import ArborescentTopology.HemisphereCharts

/-!
# Recovering every signed crossing from the projected curve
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

open Diagram

variable {i j : Bool} {V W Z : Set Ball} {d e : Diagram}

attribute [local irreducible] Ball.pt wedge slice SumBall.embed Three.round

open LocalCrossing

variable {K L M : Set RoundThree} {u : Angle ≃ₜ K} {x y : RoundThree}
variable {a b : Ball → RoundThree}

theorem ordered_middle {f : I → K} {b : Bool} (h : Ordered u (f ∘ LocalCrossing.orient b)) :
    Ordered u ((f ∘ middle) ∘ LocalCrossing.orient b) := by
  obtain ⟨l,c,m,p⟩ := h
  have t : Continuous middle := by unfold middle;fun_prop
  have j : StrictMono middle := by
    intro s t g
    change s.val < t.val at g
    apply Subtype.mk_lt_mk.mpr
    linarith
  have q (t) : LocalCrossing.orient b (middle t) = middle (LocalCrossing.orient b t) := by
    cases b
    · change σ (middle t) = middle (σ t)
      ext
      simp only [coe_symm_eq,middle]
      ring
    rfl
  exact ⟨_,c.comp t,m.comp j,by intro y; simp only [Function.comp_apply,p,q]⟩

namespace Reading

variable {n : ℕ} {D : Crossings K n} {U : Strands α K}

theorem upper (R : Reading U D u) (i) :
    U.line i (R.swap i) half = D.hi (R.number i) := by
  rw [R.matchAt,Bool.xor_self]
  rfl

theorem swap_eq (R : Reading U D u) (i) {r : Bool}
    (h : altitude (U.run i (!r) half) < altitude (U.run i r half)) : r = R.swap i := by
  change altitude (U.line i (!r) half).val < altitude (U.line i r half).val at h
  rw [R.matchAt,R.matchAt] at h
  cases r <;> cases t : R.swap i <;> try rfl
  all_goals rw [t] at h; exact ((D.above _).not_gt h).elim

theorem crossing_logic (f r g s v w : Bool) (a : f = !((r ^^ g) ^^ s)) :
    (f == (v ^^ w)) = !((((((if r then w else v) ^^ (if r then v else w)) ^^ r)
      ^^ true) ^^ g) ^^ s) := by
  subst f
  revert r g s v w
  decide

theorem sign (R : Reading U D u) (i) {w : Bool} (h : Visible (U.run i) w) :
    (w == R.direction i) = Sense.signAt u D (R.number i) := by
  obtain ⟨F,r,m,g,l⟩ := h
  have y := R.swap_eq i g
  subst r
  let f (b : Bool) := U.line i (b ^^ R.swap i) ∘ middle
  let d (b : Bool) := R.way i (b ^^ R.swap i)
  have j (b) : f b half = D.atVisit (R.number i,b) := by
    simp [f,middle_half,R.matchAt]
  have c : Sense.Chart u D (R.number i) (Sense.reframe F d (R.swap i)) :=
    Sense.make_chart (fun b => ordered_middle (R.direct i (b ^^ R.swap i))) j (fun _ _ => m _ _)
  have v : U.run i (R.swap i) half = (D.hi (R.number i)).val :=
    congrArg Subtype.val (R.upper i)
  rw [v] at l
  rw [c.sign,Sense.reframe_parity]
  have q : d false = if R.swap i then R.way i true else R.way i false := by
    unfold d
    cases R.swap i <;> rfl
  have t : d true = if R.swap i then R.way i false else R.way i true := by
    unfold d
    cases R.swap i <;> rfl
  rw [q,t]
  exact crossing_logic _ _ _ _ _ _ l

theorem signs (R : Reading U D u) {w : α → Bool} (h : ∀ i, Visible (U.run i) (w i)) :
    R.convert w = Sense.signAt u D := by
  funext x
  obtain ⟨i,rfl⟩ := R.number.surjective x
  rw [R.converted]
  exact R.sign i (h i)

end Reading

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
