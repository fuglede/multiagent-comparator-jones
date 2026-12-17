import ArborescentTopology.BendSlices

/-!
# A local replacement preserving the marked double points is an ambient isotopy
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

open ExitOrder

variable {α : Type} {z : α → Angle} {o : α → Bool} {x : Plane}
    {d r u v : ℝ} {a : Angle} {i j : α} {b c : Bool}

theorem Windows.endpoint (w : Windows z m d) (k) : branch z k d ∈ outside z d := by
  intro i u l h
  have t := (w.unique (j:=k.1) (v:=sign k.2 * d) l.le
    (by rw [signed_abs _ w.pos.le]) h).2
  rw [t,signed_abs _ w.pos.le] at l
  exact lt_irrefl _ l

def Ground (z : α → Angle) (d : ℝ) (F G : Angle → Space) :=
  ∀ a ∈ outside z d, (F a).1 = (G a).1

theorem Raised.slices {h} (l : Raised z o d h) (e : Ground z d F G) (k : 0 < d) (a) :
    Related o (slice F z d) (slice G z d) (liftAt F h a) (liftAt G h a) := by
  rcases Bend.cover z d a with g|⟨⟨i,b⟩,u,t,rfl⟩
  · exact .inl ⟨l.low _ g,Prod.ext (e _ g) rfl⟩
  obtain ⟨v,rfl⟩ := offset_onto k t
  have a := (l.high (i,b) _ t).trans (rise_offset k _ v)
  exact .inr ⟨i,b,v,Prod.ext rfl a,Prod.ext rfl a⟩

theorem Windows.isotope [Finite α] (w : Windows z m d) (p : Marked F m s)
    (q : Marked G m s) (j : Function.Injective o)
    (v : ∀ i k, z i = m k → o i = upper s k) (e : Ground z d F G) :
    Ambient (knot F) (knot G) := by
  obtain ⟨h,l,t⟩ := w.raise p.distinct v
  have a := height p (ordered_marked p l.cont t) (fun _ => rfl)
  have b := height q (ordered_marked q l.cont t) (fun _ => rfl)
  refine a.trans (Ambient.trans ?_ b.symm)
  refine caps (w.peak p) (w.peak q) j (fun i y => ?_) (l.slices e w.pos)
  simpa [slice,offset] using e _ (w.endpoint (i,y))

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
