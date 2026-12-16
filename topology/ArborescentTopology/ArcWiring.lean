import ArborescentTopology.Paired

/-!
# The endpoint permutation of the two embedded arcs in each tile
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Topology unitInterval Ball SumBall

def WiredAt {X : Type} [TopologicalSpace X] (S : Set X) (p : Wiring) (f : Port → X) :=
  match p with
  | .h => Paired S (f (false,false)) (f (true,false)) (f (false,true)) (f (true,true))
  | .v => Paired S (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true))
  | .x => Paired S (f (false,false)) (f (true,true)) (f (false,true)) (f (true,false))
  | .ring => False

abbrev Wired (A : Set Ball) (p : Wiring) := WiredAt A p corner

namespace WiredAt

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Set X} {p : Wiring} {f : Port → X}

theorem image (h : WiredAt A p f) {g : X → Y} (c : Continuous g) (j : Function.Injective g) :
    WiredAt (g '' A) p (g ∘ f) := by
  cases p <;> unfold WiredAt at h ⊢
  all_goals first | exact h.image c j | exact h

theorem shift (u v) (h : WiredAt A p (f ∘ shiftPort u v)) : WiredAt A p f := by
  cases u <;> cases v <;> cases p <;> unfold WiredAt at h ⊢
  all_goals first | exact h | exact h.reverse | exact h.swap | exact h.swap.reverse

theorem rotate (h : WiredAt A p (f ∘ spin)) : WiredAt A p.rotate f := by
  cases p <;> simp only [Wiring.rotate, WiredAt] at h ⊢
  all_goals first | exact h.reverse | exact h.swap | exact h.swap.first

end WiredAt

variable {A : Set Ball} {p : Wiring}

theorem Wired.apply (h : Wired A p) (g : M) (l : V) (k : g.det = 1) (u : Port → Port)
    (e : ∀ z, onSphere ⟨g, l⟩ (mark z) = mark (u z)) :
    WiredAt (action g l A) p (corner ∘ u) := by
  obtain ⟨H, _, r⟩ := marking_path ⟨g, l⟩ k
  let f := coneMap (H.atTime 1)
  have a : f ∘ corner = corner ∘ u := by
    funext z
    change coneMap _ (pt _ _) = pt _ _
    rw [coneMap_pt, r, e]
  have b : ⇑(H.atTime 1) = onSphere ⟨g, l⟩ := funext r
  rw [action, ← b, applyMap_homeo, ← a]
  exact WiredAt.image h f.continuous f.injective

theorem Wired.turn (h : Wired A p) : Wired (action M.turn ⟨0,1⟩ A) p.rotate :=
  WiredAt.rotate (h.apply _ _ (by decide) spin spin_mark)

theorem Wired.translate (h : Wired A p) (k : V) : Wired (action M.one k A) p :=
  WiredAt.shift _ _ (h.apply _ _ (by decide) _ (shift_mark k))

theorem Wired.mirror (h : Wired A p) : Wired (SumBall.mirror '' A) p := by
  have e : SumBall.mirror ∘ corner = corner ∘ shiftPort true false := by
    funext z
    exact (reflection_arrow ((true,true),(true,true)) z.1 z.2).1
  have a := WiredAt.image h SumBall.mirror.continuous SumBall.mirror.injective
  rw [e] at a
  exact WiredAt.shift _ _ a

open Patch (endpoint track)

attribute [local irreducible] Ball.pt slice

theorem wired_flat : Wired flat .h := by
  have a (b) : Segment (Resolution.strand b) (corner (false,b)) (corner (true,b)) := by
    refine Segment.mk (f := fun s => slice s (endpoint b))
      (slice_continuous.comp (continuous_id.prodMk continuous_const)) ?_ ?_ ?_
    · intro s t e
      exact (slice_eq.mp e).2.resolve_right (by rw [norm_endpoint]; norm_num)
    · exact (slice_end false _).trans (by rw [disk_mark]; rfl)
    · exact (slice_end true _).trans (by rw [disk_mark]; rfl)
  refine ⟨_, _, a false, a true, ?_, Resolution.horizontal_strands.symm⟩
  rw [Set.disjoint_left]
  rintro _ ⟨s,rfl⟩ ⟨t,e⟩
  have z := (slice_eq.mp e).1
  have u := congrArg (disk false) z
  rw [disk_mark, disk_mark] at u
  cases mark_injective u

theorem wired_vertical : Wired (slope ⟨0,1⟩) .v := by
  have a := wired_flat.turn
  change Wired (action M.turn _ (slope ⟨1,0⟩)) Wiring.v at a
  rw [action_slope _ _ _ (by decide), slope_sign (d := M.turn.act ⟨1,0⟩) (e := ⟨0,1⟩) (Or.inr rfl)] at a
  exact a

theorem wired_crossing (inv) : Wired (crossing inv) .x := by
  let f (b : Bool) (s : I) := slice s (track inv b s)
  have inj (b d : Bool) (s t : I) (e : f b s = f d t) : s=t ∧ b=d := by
    obtain ⟨k, l⟩ := slice_eq.mp e
    have r : norm (track inv b s).val ≠ 1 := by
      rw [ne_eq, Patch.track, rotate_rim_iff, norm_endpoint]
      norm_num
    obtain rfl := l.resolve_right r
    refine ⟨rfl, ?_⟩
    have m := congrArg (Patch.rotate (-Disk.side inv (s : ℝ))) k
    simp only [Patch.track, Patch.rotate_add, neg_add_cancel, Patch.rotate_zero] at m
    have z := congrArg (disk false) m
    rw [disk_mark, disk_mark] at z
    exact congrArg Prod.snd (mark_injective z)
  have a (b) : Segment (Set.range (f b)) (corner (false,b)) (corner (true,!b)) := by
    refine Segment.mk ?_ (fun _ _ h => (inj _ _ _ _ h).1) ?_ ?_
    · have h : Continuous (track inv b) := by
        apply Continuous.subtype_mk
        exact (Patch.arc_continuous inv b).fst
      exact slice_continuous.comp (continuous_id.prodMk h)
    · unfold f
      rw [track_start]
      exact (slice_end false _).trans (by rw [disk_mark]; rfl)
    · unfold f
      rw [track_end]
      exact (slice_end true _).trans (by rw [disk_mark]; rfl)
  refine ⟨_, _, a false, a true, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨s,rfl⟩ ⟨t,e⟩
    cases (inj _ _ _ _ e).2
  · ext x
    simp [f, crossing, Bool.exists_bool]

end Jones.Arborescent.Pillow.Geometry.Diagram
