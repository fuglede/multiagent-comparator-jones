import ArborescentTopology.SectorPairs

/-!
# Cyclic order of a finite collection of marked points on the circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch Winding

namespace CircuitOrder

variable {α : Type} {x y z : Angle} {t a b : ℝ} {g : α → Angle}

/-- Positive length of the arc, with one full period when the marks coincide. -/
def dist (x y : Angle) := ((AddCircle.equivIoc (2:ℝ) 0) (y-x)).val

theorem positive (x y) : 0 < dist x y :=
  ((AddCircle.equivIoc (2:ℝ) 0) (y-x)).prop.1

theorem bounded (x y) : dist x y ≤ 2 :=
  (((AddCircle.equivIoc (2:ℝ) 0) (y-x)).prop.2).trans (zero_add _).le

theorem value (x y) : phase (dist x y) = y - x := AddCircle.coe_equivIoc

theorem unique (l : 0 < t) (u : t ≤ 2) (e : phase t = y - x) : dist x y = t :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ioc
    (show dist x y ∈ Set.Ioc (0:ℝ) (0+2) from ⟨positive _ _,by simpa using bounded x y⟩)
    ⟨l,by simpa using u⟩).mp ((value x y).trans e.symm)

theorem short (v : x ≠ y) : dist x y < 2 := by
  apply (bounded x y).lt_of_ne
  intro b
  have t := value x y
  rw [b] at t
  exact v (sub_eq_zero.mp (t.symm.trans (show phase 2 = 0 from phase_iff.mpr ⟨1,by norm_num⟩))).symm

theorem reach (h : phase a = x) (y : Angle) : phase (a + dist x y) = y := by
  change phase a + phase (dist x y) = y
  rw [h,value,add_sub_cancel]

theorem length (h : a < b) (k : b ≤ a + 2) : dist (phase a) (phase b) = b - a :=
  unique (sub_pos.mpr h) (by linarith) rfl

theorem subtract (h : dist x y < dist x z) : dist y z = dist x z - dist x y := by
  refine unique (sub_pos.mpr h) (by linarith [bounded x z,positive x y]) ?_
  change phase (dist x z) - phase (dist x y) = _
  rw [value,value,sub_sub_sub_cancel_right]

def Next (g : α → Angle) (f : α → α) := ∀ i j, dist (g i) (g (f i)) ≤ dist (g i) (g j)

variable {f : α → α} [Finite α]

theorem Next.all (h : Next g f) (w : Function.Injective g) {S : Set α} (b : S.Nonempty)
    (k : ∀ i ∈ S, f i ∈ S) : S = Set.univ := by
  have : Nonempty S := b.to_subtype
  apply Set.eq_univ_of_forall
  intro j
  obtain ⟨i,u⟩ := Finite.exists_min (fun i : S => dist (g i.val) (g j))
  rcases (h i.val j).eq_or_lt with e|e
  · have m := congrArg phase e
    rw [value,value] at m
    exact (w (sub_left_inj.mp m)) ▸ k i.val i.prop
  have w := u ⟨f i.val,k _ i.prop⟩
  have l := subtract e
  linarith [positive (g i.val) (g (f i.val))]

theorem cyclic [Nonempty α] (v : Function.Injective g) :
    ∃ π : Equiv.Perm α, Next g π := by
  choose π k using fun i => Finite.exists_min (fun j => dist (g i) (g j))
  have h : Next g π := k
  have w : Set.range π = Set.univ := h.all v (Set.range_nonempty π)
    (fun i _ => Set.mem_range_self i)
  have s := Set.range_eq_univ.mp w
  exact ⟨Equiv.ofBijective π ⟨Finite.injective_iff_surjective.mpr s,s⟩,h⟩

end CircuitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
