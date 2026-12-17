import ArborescentTopology.RowMove

/-!
# Reading a stack of rows with an exchange at either end
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

open Sum

variable {ι κ μ ν : Type}

open Model.Part

namespace Strip

variable {α : Type} {F : α → Lane ι} {V U : Bridge} {p q : ι × ι} {L : List (Gate ι)}
    {i j : α} {R : List α} {f : ι → Prop}

def nextEdge (F : α → Lane ι) (q : ι × ι) : List α → ι × ι
  | [] => q
  | j :: _ => (F j).bot

def rows (F : α → Lane ι) (after : Bool) (U : Bridge) (q : ι × ι) : List α → List (Gate ι)
  | [] => []
  | j :: R => (F j).draw after ++
      (seam (if R.isEmpty then U else .straight) (F j).top (nextEdge F q R) ++ rows F after U q R)

def initial (F : α → Lane ι) (U : Bridge) (p q : ι × ι) (R : List α) :=
  seam (if R.isEmpty then U else .straight) p (nextEdge F q R) ++ rows F false U q R

def finalRows (F : α → Lane ι) (V : Bridge) (p q : ι × ι) (R : List α) :=
  seam V p (nextEdge F q R) ++ rows F true .straight q R

theorem initial_cons (F : α → Lane ι) (U : Bridge) (p q : ι × ι) (i : α) (R : List α) :
    initial F U p q (i :: R) = seam .straight p (F i).bot ++ (F i).draw false ++
      initial F U (F i).top q R := by
  rw [List.append_assoc]
  rfl

theorem final_cons (F : α → Lane ι) (V : Bridge) (p q : ι × ι) (i : α) (R : List α) :
    finalRows F V p q (i :: R) = seam V p (F i).bot ++ (F i).draw true ++
      seam .straight (F i).top (nextEdge F q R) ++ rows F true .straight q R := by
  simp only [finalRows,nextEdge,rows,ite_self,List.append_assoc]

inductive Chain (F : α → Lane ι) : Bridge → List α → Bridge → Prop
  | nil (V : Bridge) : Chain F V [] V
  | cons {V T U : Bridge} {i : α} {R : List α} (a : (F i).Valid V T) (h : Chain F T R U) : Chain F V (i :: R) U

theorem Both.seam (a : Both f p) (b : Both f q) (V : Bridge) : Uses f (seam V p q) :=
  Uses.bridge a.1 a.2 b.1 b.2 _

theorem Lane.External.bottom {x : Lane ι} (h : x.External f) : Both f x.bot :=
  ⟨h.2.2 _,h.2.2 _⟩

theorem Lane.External.upper {x : Lane ι} (h : x.External f) : Both f x.top :=
  ⟨h.2.2 _,h.2.2 _⟩

theorem Lane.External.gates {x : Lane ι} (h : x.External f) (after : Bool) :
    Uses f (x.draw after) := by
  cases after <;> exact ((Uses.wire (h.2.2 _) (h.2.2 _)).append
    (Uses.tile h.1 (h.2.2 _) (h.2.2 _) (h.2.2 _) _)).append
    (Uses.tile (h.2.2 _) h.2.1 (h.2.2 _) (h.2.2 _) _)

theorem rows_external (b : Both f q) (g : ∀ i ∈ R, (F i).External f) (after : Bool) (U : Bridge) :
    Both f (nextEdge F q R) ∧ Uses f (rows F after U q R) := by
  induction R with
  | nil => exact ⟨b,.nil _⟩
  | cons i R ih =>
    have w := g i (.head _)
    obtain ⟨u,v⟩ := ih (fun j t => g j (.tail _ t))
    exact ⟨w.bottom,(w.gates _).append ((w.upper.seam u _).append v)⟩

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
