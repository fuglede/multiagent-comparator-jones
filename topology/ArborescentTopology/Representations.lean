import ArborescentTopology.SewFlat
import ArborescentTopology.LocalContractions

/-!
# From fundamental group representations to systems with matching transport
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open _root_.Path.Homotopic.Quotient

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {o x y : X}

theorem routes [PathConnectedSpace X] (o : X) :
    ∃ r : ∀ x, Route o x, r o = .refl o := by
  let f (z) : Route o z := .mk (PathConnectedSpace.somePath o z)
  exact ⟨fun z => (f o).symm.trans (f z),symm_trans _⟩

theorem of_representation [PathConnectedSpace X] (m : FundamentalGroup X o →* G) :
    ∃ S : System X G, ∀ p : Route o o, S.val p = m (.of p) := by
  obtain ⟨s,a⟩ := routes o
  let d {x y : X} (p : Route x y) : FundamentalGroup X o :=
    .of (((s x).trans p).trans (s y).symm)
  refine ⟨⟨fun p => m (d p),?_⟩,?_⟩
  · intro x y z p q
    rw [← map_mul]
    apply congrArg m
    change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath _
    apply congrArg FundamentalGroup.fromPath
    change _ = (((s x).trans p).trans (s y).symm).trans (((s y).trans q).trans (s z).symm)
    simp only [trans_assoc]
    rw [← trans_assoc (s y).symm (s y),symm_trans,refl_trans]
  intro p
  change m (d p) = _
  unfold d
  rw [a,refl_trans,show (refl o).symm = refl o by rfl,trans_refl]

def System.change (a : System X G) (f : X → G) : System X G where
  val {x y} p := f y * a.val p * (f x)⁻¹
  trans p q := by rw [a.trans];simp [mul_assoc]

theorem same_loops [PathConnectedSpace X] (a b : System X G)
    (h : ∀ p : Route o o, a.val p = b.val p) :
    ∃ f : X → G, f o = 1 ∧ ∀ {x y} (p : Route x y), a.val p = (b.change f).val p := by
  obtain ⟨s,t⟩ := routes o
  let f x := a.val (s x) * (b.val (s x))⁻¹
  refine ⟨f,by simp [f,t,a.refl,b.refl],?_⟩
  intro x y p
  have e := h (((s x).trans p).trans (s y).symm)
  rw [a.trans,b.trans,a.trans,b.trans,a.inv,b.inv] at e
  have j := congrArg (fun z => a.val (s y) * z * (a.val (s x))⁻¹) e
  simpa [System.change,f,mul_assoc] using j

theorem match_seam [PathConnectedSpace X] (a : System X G) (b : System Y G)
    (f : C(X,Y)) (u : Function.Injective f)
    (t : ∀ p : Route o o, a.val p = b.val (p.map f)) :
    ∃ c : System Y G, (∀ p : Route (f o) (f o), c.val p = b.val p) ∧
      ∀ {x y} (p : Route x y), a.val p = c.val (p.map f) := by
  obtain ⟨k,d,e⟩ := same_loops a (b.pullback f) t
  let g := Function.extend f k (fun _ => 1)
  have w (z) : g (f z) = k z := u.extend_apply _ _ _
  refine ⟨b.change g,fun p => by simp [System.change,w,d],?_⟩
  intro x y p
  rw [e]
  simp only [System.change,System.pullback,w]

end Jones.Arborescent.Pillow.Geometry.Holonomy
