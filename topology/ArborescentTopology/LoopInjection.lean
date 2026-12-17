import ArborescentTopology.GluedLoops

/-!
# Injectivity on fundamental groups under composition and change of basepoint
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open _root_.Path.Homotopic.Quotient

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z}

def Injects (k : Continuous f) :=
  ∀ x, Function.Injective (FundamentalGroup.map (⟨f,k⟩ : C(X,Y)) x)

theorem Injects.paths {k : Continuous f} (a : Injects k) (x : X) :
    Function.Injective (fun p : Route x x => p.map (⟨f,k⟩ : C(X,Y))) := by
  intro p q j
  exact congrArg FundamentalGroup.toPath
    (a x (a₁ := .of p) (a₂ := .of q) (congrArg FundamentalGroup.fromPath j))

theorem cancel_paths {x y : X} {p q : Route y y} (r : Route x y)
    (e : (r.trans p).trans r.symm = (r.trans q).trans r.symm) : p = q := by
  have t := congrArg (fun w : Route x x => (r.symm.trans w).trans r) e
  simp only [trans_assoc,symm_trans,trans_refl] at t
  rwa [← trans_assoc,← trans_assoc,symm_trans,refl_trans,refl_trans] at t

theorem injects_at [PathConnectedSpace X] {k : Continuous f} (x : X)
    (a : Function.Injective (FundamentalGroup.map (⟨f,k⟩ : C(X,Y)) x)) :
    Injects k := by
  intro y p q t
  let r : Route x y := .mk (PathConnectedSpace.somePath x y)
  let h : C(X,Y) := ⟨f,k⟩
  have e : p.toPath.map h = q.toPath.map h := congrArg FundamentalGroup.toPath t
  have d : ((r.trans p.toPath).trans r.symm).map h =
      ((r.trans q.toPath).trans r.symm).map h := by
    simp only [map_trans,e]
  have u := a (a₁ := .of ((r.trans p.toPath).trans r.symm))
    (a₂ := .of ((r.trans q.toPath).trans r.symm)) (congrArg FundamentalGroup.fromPath d)
  exact congrArg FundamentalGroup.fromPath (cancel_paths r (congrArg FundamentalGroup.toPath u))

theorem Injects.comp {k : Continuous f} {l : Continuous g} (b : Injects l)
    (a : Injects k) : Injects (l.comp k) := by
  intro x p q u
  have e : p.toPath.map ((⟨g,l⟩ : C(Y,Z)).comp ⟨f,k⟩) =
      q.toPath.map ((⟨g,l⟩ : C(Y,Z)).comp ⟨f,k⟩) := congrArg FundamentalGroup.toPath u
  rw [map_comp,map_comp] at e
  exact congrArg FundamentalGroup.fromPath (a.paths x (b.paths _ e))

theorem homeo (e : X ≃ₜ Y) : Injects e.continuous := by
  intro x p q u
  let i : C(X,Y) := ⟨e,e.continuous⟩
  let j : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  have a : p.toPath.map i = q.toPath.map i := congrArg FundamentalGroup.toPath u
  have b : p.toPath.map (j.comp i) = q.toPath.map (j.comp i) := by
    rw [map_comp,map_comp,a]
  have v : j.comp i = ContinuousMap.id X := ContinuousMap.ext e.symm_apply_apply
  rw [v] at b
  have t (r : Route x x) : r.map (ContinuousMap.id X) = r := by
    induction r using _root_.Path.Homotopic.Quotient.ind with
    | mk r => rfl
  rw [t,t] at b
  exact congrArg FundamentalGroup.fromPath b

end Jones.Arborescent.Pillow.Geometry.Holonomy
