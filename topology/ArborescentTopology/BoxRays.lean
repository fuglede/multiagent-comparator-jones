import ArborescentTopology.TurnedBox

/-!
# The same ray in the original tangle and in the new pages
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

inductive Box
  | wing (i : Bool)
  | roof
  deriving DecidableEq

namespace Box

def put : Box → Ball → Model
  | wing i => flank i
  | roof => crown

def localX : Box → Vertex → ℝ
  | wing i,v => v.a - sign i*v.b
  | roof,v => -v.a

def valid : Box → Vertex → Prop
  | wing i,v => |v.a| = sign i*v.a ∧ 0 ≤ v.b
  | roof,v => v.b ≤ 0

def time (l : Box) (v : Vertex) := v.time (l.localX v)
def pin (l : Box) (v : Vertex) := v.pin (l.localX v)
def size (l : Box) (v : Vertex) := v.old (l.localX v)

variable {l : Box} {v : Vertex} {t : I}

theorem source_ray (u : l.valid v) (k : 0 < l.size v) (j : (t:ℝ) = l.time v) :
    (source (l.put (bar t (l.pin v)))).val = v.see := by
  obtain ⟨p,q,m⟩ := Vertex.old_view (v := v) (x := l.localX v) k j
  have n := Vertex.total_pos (x := l.localX v) (v := v) k
  unfold pin
  cases l with
  | wing i =>
    obtain ⟨e,h⟩ := u
    rw [put,source_flank,p,q,m]
    change _ = ((v.a/v.total,v.c/v.total),(v.b/v.total,v.z/v.total))
    rw [e,abs_of_nonneg h]
    cases i <;> simp only [localX,sign,Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq] <;>
      exact ⟨⟨by ring,trivial⟩,by ring,trivial⟩
  | roof =>
    rw [put,source_crown,p,q,m]
    change _ = ((v.a/v.total,v.c/v.total),(v.b/v.total,v.z/v.total))
    simp only [localX,abs_div,abs_neg,abs_of_pos n,abs_of_nonpos (show v.b ≤ 0 from u)]
    exact Prod.ext (Prod.ext (by dsimp only;ring) rfl) (Prod.ext (by dsimp only;ring) rfl)

end Box

def corner (i j : Bool) (t : I) := SumBall.scale i (SumBall.scale j t)

def pane (i j : Bool) (t : I) :=
  let d := (t:ℝ)-1/2
  if j then (-sign i*d,-sign i*(1-|d|)) else (sign i*(1-|d|),-sign i*d)

theorem pane_scale (j : Bool) (t : I) :
    point (sweep (around (corner false j t))) = pane false j t := by
  let s := 1/4 + 2*(corner false j t:ℝ)
  have e : sweep (around (corner false j t)) = phase (-s) := by
    change phase (-1/4 - 2*(corner false j t:ℝ)) = _
    apply congrArg phase
    unfold s
    ring
  rw [e,point_neg]
  cases j
  · have u : s = 1/4+(t:ℝ)/2 := by simp [s,corner,SumBall.scale,bit];ring
    rw [u,ray_point (by linarith [t.prop.1]) (by linarith [t.prop.2])]
    rw [show 2*(1/4+(t:ℝ)/2)-1 = (t:ℝ)-1/2 by ring]
    simp [pane,sign]
  have u : s = 3/4+(t:ℝ)/2 := by simp [s,corner,SumBall.scale,bit];ring
  have e := point_opposite (s-1)
  rw [sub_add_cancel] at e
  have l := t.prop.1
  have h := t.prop.2
  rcases le_total s 1 with q|q
  · rw [ray_point (by linarith) q]
    simp [pane,sign,abs_eq_max_neg,max_def]
    grind
  rw [e,ray_point (by linarith) (by linarith)]
  simp [pane,sign,abs_eq_max_neg,max_def]
  grind

theorem pane_point (i j : Bool) (t : I) :
    point (sweep (around (corner i j t))) = pane i j t := by
  cases i
  · exact pane_scale j t
  let s := -1/4 - 2*(corner false j t:ℝ)
  have e : sweep (around (corner true j t)) = phase (s+1) := by
    change phase (-1/4-2*(corner true j t:ℝ)) = _
    apply phase_iff.mpr
    exact ⟨-1,by simp [s,corner,SumBall.scale,bit];ring⟩
  have v : phase s = sweep (around (corner false j t)) := rfl
  rw [e,point_opposite,v,pane_scale]
  cases j <;> simp [pane,sign]

def project (i j : Bool) (t : I) (p : Plane) : Vertex :=
  ⟨(pane i j t).1,(pane i j t).2,p.1,p.2⟩

theorem target_corner (i j : Bool) (t : I) (p : Plane) :
    (target (page (corner i j t) (diskPoint p))).val = (project i j t p).see := by
  rw [target_ray,pane_point]
  rfl

theorem agree {i j : Bool} {s t : I} {p : Plane} {l : Box}
    (a : l.valid (project i j t p)) (b : 0 < l.size (project i j t p))
    (h : (s:ℝ) = l.time (project i j t p)) :
    source (l.put (bar s (l.pin (project i j t p)))) =
      target (page (corner i j t) (diskPoint p)) :=
  Subtype.ext ((Box.source_ray a b h).trans (target_corner ..).symm)

end Jones.Arborescent.Pillow.Geometry.Weave
