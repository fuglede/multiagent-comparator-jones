import ArborescentTopology.MovingPage

/-!
# Changing coordinates over the interval or over its cyclic identification
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

structure Pages (loop : Bool) (F : I → Diamond → Diamond) : Prop where
  cont : Continuous (fun z : I × Diamond => F z.1 z.2)
  bij : ∀ t, Function.Bijective (F t)
  rim : ∀ t d, SumBall.norm d.val = 1 → F t d = d
  ends : loop = false → ∀ t, t = 0 ∨ t = 1 → ∀ d, F t d = d
  closes : loop = true → ∀ d, F 0 d = F 1 d

abbrev Pattern := I → Set Plane

def Carries (loop : Bool) (a b : Pattern) :=
  ∃ F, Pages loop F ∧ ∀ t d, d.val ∈ a t ↔ (F t d).val ∈ b t

variable {loop : Bool} {F G : I → Diamond → Diamond} {a b c : Pattern}

theorem Pages.rim_iff (h : Pages loop F) (s : I) (d : Diamond) :
    SumBall.norm (F s d).val = 1 ↔ SumBall.norm d.val = 1 := by
  constructor
  · intro j
    rwa [(h.bij s).1 (h.rim _ _ j)] at j
  intro j
  rwa [h.rim _ _ j]

theorem Pages.compose (h : Pages loop F) (k : Pages loop G) :
    Pages loop (fun t d => G t (F t d)) where
  cont := k.cont.comp (continuous_fst.prodMk h.cont)
  bij t := (k.bij t).comp (h.bij t)
  rim t d j := by rw [h.rim t d j,k.rim t d j]
  ends z t p d := by rw [h.ends z t p,k.ends z t p]
  closes z d := by rw [h.closes z,k.closes z]

theorem Pages.inverse (h : Pages loop F) :
    ∃ G, Pages loop G ∧ ∀ t d, F t (G t d) = d := by
  let f (z : I × Diamond) := (z.1,F z.1 z.2)
  have k : Function.Bijective f := by
    constructor
    · rintro ⟨s,x⟩ ⟨t,y⟩ j
      obtain rfl : s = t := congrArg Prod.fst j
      exact Prod.ext rfl ((h.bij s).1 (congrArg Prod.snd j))
    rintro ⟨s,y⟩
    obtain ⟨x,rfl⟩ := (h.bij s).2 y
    exact ⟨(s,x),rfl⟩
  have c : Continuous f := continuous_fst.prodMk h.cont
  let e := (Equiv.ofBijective f k).toHomeomorphOfContinuousClosed c c.isClosedMap
  let G (t : I) (d : Diamond) := (e.symm (t,d)).2
  have p (t d) : F t (G t d) = d := by
    obtain ⟨x,rfl⟩ := (h.bij t).2 d
    have j : e.symm (t,F t x) = (t,x) := e.symm_apply_apply (t,x)
    unfold G
    rw [j]
  refine ⟨G,⟨e.symm.continuous.snd,?_,?_,?_,?_⟩,p⟩
  · exact fun t => Function.bijective_iff_has_inverse.mpr
      ⟨F t,p t,fun d => (h.bij t).1 (p t _)⟩
  · intro t d j
    exact (h.bij t).1 ((p t _).trans (h.rim _ _ j).symm)
  · intro z t v d
    exact (h.bij t).1 ((p t _).trans (h.ends z t v _).symm)
  intro z d
  apply (h.bij 0).1
  rw [p,h.closes z,p]

namespace Carries

theorem refl (a : Pattern) : Carries loop a a :=
  ⟨fun _ => id,⟨continuous_snd,fun _ => Function.bijective_id,by simp,by simp,by simp⟩,
    fun _ _ => Iff.rfl⟩

theorem symm (u : Carries loop a b) : Carries loop b a := by
  obtain ⟨F,h,v⟩ := u
  obtain ⟨G,k,w⟩ := h.inverse
  exact ⟨G,k,fun t d => by rw [v,w]⟩

theorem trans (u : Carries loop a b) (v : Carries loop b c) : Carries loop a c := by
  obtain ⟨F,h,p⟩ := u
  obtain ⟨G,k,q⟩ := v
  exact ⟨_,h.compose k,fun t d => (p t d).trans (q _ _)⟩

theorem close (u : Carries false a b) : Carries true a b := by
  obtain ⟨F,h,v⟩ := u
  exact ⟨F,⟨h.cont,h.bij,h.rim,by simp,fun _ d =>
    (h.ends rfl 0 (.inl rfl) d).trans (h.ends rfl 1 (.inr rfl) d).symm⟩,v⟩

end Carries

end Jones.Arborescent.Pillow.Geometry.Weave
