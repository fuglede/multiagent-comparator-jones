import ArborescentTopology.AbelianLoops

/-!
# Explicit transverse and longitudinal generators for annular attachment
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient

attribute [local instance] Branched.two_pos

/-- The two endpoints of a segment going across the annulus. -/
def start : Tube := (0,phase 0)
def stop : Tube := (1,phase 0)

def side (i : Bool) : C(Tube,Torus) := ⟨_,(belt_embedding i).continuous⟩

theorem start_same (i j : Bool) : side i start = side j start := by
  suffices h : ∀ b, side b start = side false start from (h i).trans (h j).symm
  rintro (_|_)
  · rfl
  exact Prod.ext (phase_iff.mpr ⟨1,by norm_num [start,SumBall.position]⟩) rfl

theorem stop_same (i j : Bool) : side i stop = side j stop := by
  suffices h : ∀ b, side b stop = side false stop from (h i).trans (h j).symm
  rintro (_|_)
  · rfl
  exact Prod.ext (phase_iff.mpr ⟨0,by norm_num [stop,SumBall.position]⟩) rfl

def edge (i j : Bool) : _root_.Path (side i start) (side i stop) :=
  ⟨⟨fun t => side j (t,phase 0),by fun_prop⟩,start_same j i,stop_same j i⟩

def horizontal (i : Bool) : FundamentalGroup Torus (side i start) :=
  .of ((mk (edge i false)).trans (mk (edge i true)).symm)

def spin : _root_.Path start start :=
  ⟨⟨fun t => (0,phase (2*t.val)),continuous_const.prodMk
    (phase_quotient.continuous.comp (by fun_prop))⟩,
    Prod.ext rfl (by simp [start]),Prod.ext rfl (phase_iff.mpr ⟨1,by norm_num [start]⟩)⟩

def circle : FundamentalGroup Tube start := .of (mk spin)
def vertical (i : Bool) := FundamentalGroup.map (side i) start circle

variable {G : Type} [AddCommGroup G] {c : Cochain Torus G} {a b : G}

theorem spin_integral {d : Cochain Tube G} (h : Closed d) (u : Circ d b) :
    integral h (mk spin) = b := by
  obtain ⟨F,t,v⟩ := u
  let g : I → I × ℝ := fun s => (0,2*s.val)
  have w : Periods.Potential (pull d spin) (F ∘ g) :=
    t.pullback (show Continuous g by unfold g; fun_prop)
  rw [Periods.integrate h spin w]
  change F (g 1) - F (g 0) = b
  simpa [g] using congrArg (· - F (0,0)) (v 0 0 1)

theorem vertical_value (h : Closed c) (u : Row c a b) (i : Bool) :
    evaluate h _ (classOf (vertical i)) = b := by
  rw [evaluate_class]
  change integral h ((mk spin).map (side i)) = _
  exact (integral_pull (h.pullback (side i).continuous) _ h (side i) rfl).symm.trans
    (spin_integral _ (u.belt_period i))

theorem horizontal_value (h : Closed c) (u : Row c a b) (i : Bool) :
    evaluate h _ (classOf (horizontal i)) = a := by
  obtain ⟨F,t,v⟩ := u
  rw [evaluate_class]
  change integral h ((mk (edge i false)).trans (mk (edge i true)).symm) = _
  rw [integral_trans, integral_symm]
  let g (j : Bool) (s : I) := strip j (s,0)
  have w (j) : integral h (mk (edge i j)) = F (g j 1) - F (g j 0) :=
    Periods.integrate h (edge i j) (t.pullback ((strip_continuous j).comp
      (continuous_id.prodMk continuous_const)))
  have e : g true 1 = g false 1 := by norm_num [g,strip,SumBall.position]
  have d : g true 0 = period (g false 0) ⟨1,0⟩ := by norm_num [g,strip,SumBall.position,period]
  rw [w,w,e,d,v,one_zsmul,zero_zsmul]
  abel

end Jones.Arborescent.Pillow.Geometry.Holonomy
