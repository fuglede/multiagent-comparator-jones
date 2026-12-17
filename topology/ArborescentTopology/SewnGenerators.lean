import ArborescentTopology.TransportSets

/-!
# Generation of the fundamental group by the two sides at a common seam
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods
open _root_.Path.Homotopic.Quotient

variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [Group G]

def reaches (w : System X G) (H : Subgroup G) (o x : X) (g : G) :=
  ∃ p : Route o x, (w.val p)⁻¹ * g ∈ H

theorem tracks_reaches (w : System X G) (H : Subgroup G) (o : X) :
    Tracks w (reaches w H o) := by
  intro x y p g
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q.trans p,by rw [w.trans,mul_inv_rev,mul_assoc,inv_mul_cancel_left]; exact h⟩
  rintro ⟨q,h⟩
  exact ⟨q.trans p.symm,by rw [w.trans,w.inv,mul_inv_rev,inv_inv,mul_assoc]; exact h⟩

theorem reaches_base {w : System X G} {H : Subgroup G} {o : X}
    (h : ∀ p : Route o o, w.val p ∈ H) (g : G) : reaches w H o o g ↔ g ∈ H := by
  constructor
  · rintro ⟨p,t⟩
    exact (H.mul_mem_cancel_left (H.inv_mem (h p))).mp t
  exact fun a => ⟨.refl _,by rw [w.refl,inv_one,one_mul]; exact a⟩

variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y]
    [PathConnectedSpace Z]

theorem seam_generates (P : Ports Z X Y) (s : LocalExtension X) (t : LocalExtension Y)
    (u : LocalExtension P.Space) (o : Z) (w : System P.Space G) (H : Subgroup G)
    (l : ∀ p : Route (P.l o) (P.l o), w.val (p.map (leftSide P)) ∈ H)
    (r : ∀ p : Route (P.r o) (P.r o), w.val (p.map (rightSide P)) ∈ H)
    (p : Route (P.left (P.l o)) (P.left (P.l o))) : w.val p ∈ H := by
  have := s.local_paths
  have := t.local_paths
  obtain ⟨v⟩ := u.small_loops
  let a := w.pullback (leftSide P)
  let b := w.pullback (rightSide P)
  let f := reaches a H (P.l o)
  let g := reaches b H (P.r o)
  have i (c) : f (P.l o) c ↔ c ∈ H := reaches_base (w := a) l _
  have j (c) : g (P.r o) c ↔ c ∈ H := reaches_base (w := b) r _
  have m (z) : f (P.l z) = g (P.r z) := by
    let d := PathConnectedSpace.somePath o z
    let q := d.map P.a.continuous
    let k := d.map P.b.continuous
    have e : a.val (.mk q) = b.val (.mk k) :=
      w.same (q.map P.left_continuous) (k.map P.right_continuous) (fun u => P.seam (d u))
    funext c
    let h := (a.val (.mk q))⁻¹ * c
    have F : f (P.l o) h ↔ f (P.l z) (a.val (.mk q) * h) :=
      tracks_reaches a H _ (.mk q) _
    have R : g (P.r o) h ↔ g (P.r z) (b.val (.mk k) * h) :=
      tracks_reaches b H _ (.mk k) _
    rw [← e,show a.val (.mk q) * h = c from mul_inv_cancel_left _ _] at R
    rw [show a.val (.mk q) * h = c from mul_inv_cancel_left _ _] at F
    exact propext (F.symm.trans ((i h).trans ((j h).symm.trans R)))
  let A := P.combine (f := f) (g := g) m
  have tr : Tracks w A := by
    apply tracks_union P v
    · rw [show A ∘ P.left = f from funext (P.combine_left m)]
      exact tracks_reaches _ _ _
    rw [show A ∘ P.right = g from funext (P.combine_right m)]
    exact tracks_reaches _ _ _
  have e := tr p 1
  rw [show A (P.left (P.l o)) = f (P.l o) from P.combine_left m _,mul_one,i,i] at e
  exact e.mp H.one_mem

end Jones.Arborescent.Pillow.Geometry.Holonomy
