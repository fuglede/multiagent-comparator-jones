import ArborescentTopology.DiagramAlexander

/-!
# The components over a piece with zero winding
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {c : Cochain X ℤ} {F : X → ℤ}

def layer (c : Cochain X ℤ) (F : X → ℤ) (m : ℤ) (x : X) : Sheet c := ⟨x,F x + m⟩
def level (F : X → ℤ) (p : Sheet c) : ℤ := p.label - F p.base

omit [TopologicalSpace X] in
theorem level_layer (c : Cochain X ℤ) (F : X → ℤ) (m : ℤ) (x : X) :
    level F (layer c F m x) = m := by simp [level,layer]

omit [TopologicalSpace X] in
theorem layer_level (F : X → ℤ) (p : Sheet c) : layer c F (level F p) p.base = p := by
  simp [level,layer]

theorem layer_continuous (u : Potential c F) (m : ℤ) : Continuous (layer c F m) :=
  Sheet.continuous continuous_id (u.translate m)

theorem level_constant (u : Potential c F) (p : Sheet c) :
    ∀ᶠ q in 𝓝 p, level F q = level F p := by
  have t := Sheet.potential (show Closed c from (Exact.closed ⟨F,u⟩)) (continuous_id (X := Sheet c))
  filter_upwards [t p,u.pullback Sheet.base_continuous p] with q a b
  exact sub_eq_sub_iff_sub_eq_sub.mpr (a.symm.trans b)

theorem layer_detection (u : Potential c F) {b : Cochain (Sheet c) ℚ}
    (j : ∀ m : ℤ, Exact (pull b (layer c F m))) : Exact b := by
  choose L a using j
  refine ⟨fun p => L (level F p) p.base,fun p => ?_⟩
  have t := (a (level F p)).pullback Sheet.base_continuous p
  filter_upwards [t,level_constant u p] with q e w
  change b (layer c F (level F p) p.base) (layer c F (level F p) q.base) = _ at e
  rw [layer_level,← w,layer_level] at e
  rw [w] at e ⊢
  exact e

def assembled (c : Cochain X ℤ) (F : X → ℤ) (a : ℤ → Cycles X) : Cochain (Sheet c) ℚ :=
  fun p q => (a (level F p)).val p.base q.base

theorem layer_closed (u : Potential c F) (a : ℤ → Cycles X) : Closed (assembled c F a) := by
  intro p
  obtain ⟨g,t⟩ := is_cycle (a (level F p)) p.base
  refine ⟨g ∘ Sheet.base,?_⟩
  filter_upwards [level_constant u p,Sheet.base_continuous.continuousAt.eventually t] with q e h
  have j := h.pullback Sheet.base_continuous.continuousAt (show q.base = _ from rfl)
  filter_upwards [j] with r m
  rw [assembled,e]
  exact m

theorem components_dual (u : Potential c F) :
    Function.Bijective (fun b : H1 (Sheet c) => fun m : ℤ => onOne (layer_continuous u m) b) := by
  constructor
  · intro a b e
    obtain ⟨f,rfl⟩ := represent a
    obtain ⟨g,rfl⟩ := represent b
    exact (cls_eq f g).mpr (layer_detection u fun m =>
      (cls_eq (restrictCycles (layer_continuous u m) f)
        (restrictCycles (layer_continuous u m) g)).mp (congrFun e m))
  intro t
  choose a e using fun m => represent (t m)
  refine ⟨cls ⟨_,layer_closed u a⟩,funext fun m => ?_⟩
  rw [← e]
  apply congrArg cls
  apply Subtype.ext
  funext x y
  change (a (level F (layer c F m x))).val x y = _
  rw [level_layer]

end Jones.Arborescent.Pillow.Geometry.Alexander
