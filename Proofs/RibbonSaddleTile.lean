import Proofs.RibbonSmoothingEmbedding

/-!
# Boundary transitions in a subdivided smoothing tile

The finite calculation uses two columns, four levels, and four
bearings. The boundary search stops as soon as it reaches a north
or south dart on either interface.
-/

namespace Jones.RibbonGraph.SaddleTile

structure Dart where
  level : Fin 4
  right : Bool
  bearing : Fin 4
  deriving DecidableEq

/-- The extra middle vertical band belongs to the left column in
the bridged cap-cup tile. -/
def hasDown (cap bridge : Bool) (level : Nat) (right : Bool) : Bool :=
  level != 1 || !cap || (bridge && !right)

/-- A cap and cup occupy the two internal levels. The vertical tile
uses just the first internal level for its bridge. -/
def hasAcross (cap bridge : Bool) (level : Nat) : Bool :=
  (level == 1 && (cap || bridge)) || (level == 2 && cap)

def partner (cap bridge : Bool) (a : Dart) : Dart :=
  match a.bearing.val with
  | 0 => if !a.right && hasAcross cap bridge a.level.val then
      ⟨a.level,true,2⟩ else a
  | 1 => if h : a.level.val < 3 then
      if hasDown cap bridge a.level.val a.right then
        ⟨⟨a.level.val+1,by omega⟩,a.right,3⟩ else a
    else a
  | 2 => if a.right && hasAcross cap bridge a.level.val then
      ⟨a.level,false,0⟩ else a
  | _ => if 0 < a.level.val && hasDown cap bridge (a.level.val-1) a.right then
        ⟨⟨a.level.val-1,by omega⟩,a.right,1⟩ else a

def turn (a : Dart) : Dart :=
  ⟨a.level,a.right,⟨(a.bearing.val+1)%4,Nat.mod_lt _ (by decide)⟩⟩

def boundary (cap bridge : Bool) (a : Dart) : Dart := turn (partner cap bridge a)

def interface (a : Dart) : Bool :=
  (a.level.val == 0 || a.level.val == 3) && (a.bearing.val == 1 || a.bearing.val == 3)

def inward (bottom right : Bool) : Dart :=
  if bottom then ⟨3,right,3⟩ else ⟨0,right,1⟩

def outward (bottom right : Bool) : Dart :=
  if bottom then ⟨3,right,1⟩ else ⟨0,right,3⟩

/-- A bounded search for the first visit to a marked vertex. -/
def firstVisit {α : Type} (next : α → α) (test : α → Bool) : Nat → α → Option α
  | 0, a => if test a then some a else none
  | fuel+1, a => if test a then some a else firstVisit next test fuel (next a)

theorem firstVisit_map {α β : Type} (map : α → β) (step : α → α) (target : β → β)
    (test : α → Bool) (targetTest : β → Bool)
    (test_eq : ∀ a, targetTest (map a) = test a)
    (step_eq : ∀ a, test a = false → target (map a) = map (step a))
    (fuel : Nat) (a : α) :
    firstVisit target targetTest fuel (map a) = (firstVisit step test fuel a).map map := by
  induction fuel generalizing a with
  | zero =>
    cases h : test a <;> simp [firstVisit,test_eq,h]
  | succ fuel ih =>
    cases h : test a
    · simp [firstVisit,test_eq,h,step_eq a h,ih]
    · simp [firstVisit,test_eq,h]

/-- Every successful first visit comes from a path with no prior visit. -/
inductive FirstArrival {α : Type} (next : α → α) (test : α → Bool) : α → α → Prop
  | here {a : α} : test a = true → FirstArrival next test a a
  | advance {a b : α} : test a = false → FirstArrival next test (next a) b →
      FirstArrival next test a b

theorem firstVisit_arrival {α : Type} {next : α → α} {test : α → Bool}
    {fuel : Nat} {a b : α} (h : firstVisit next test fuel a = some b) :
    FirstArrival next test a b := by
  induction fuel generalizing a b with
  | zero =>
    cases eq : test a <;> simp [firstVisit,eq] at h
    cases h
    exact .here eq
  | succ fuel ih =>
    cases eq : test a <;> simp [firstVisit,eq] at h
    · exact .advance eq (ih h)
    · cases h
      exact .here eq

def firstReturn (cap bridge : Bool) (a : Dart) : Option Dart :=
  firstVisit (boundary cap bridge) interface 16 (boundary cap bridge a)

/-- The saddle adds a turnback for top-left and bottom-right entries
of a vertical tile. It removes the turnback for the other entries of a
cap-cup tile. -/
def effectiveCap (cap bridge bottom right : Bool) : Bool :=
  cap != (bridge && ((bottom == right) != cap))

def routeOut (cap bottom right : Bool) : Dart :=
  if cap then outward bottom (!right) else outward (!bottom) right

theorem firstReturn_eq (cap bridge bottom right : Bool) :
    firstReturn cap bridge (inward bottom right) = some (routeOut (effectiveCap cap bridge bottom right) bottom right) := by
  cases cap <;> cases bridge <;> cases bottom <;> cases right <;> decide +kernel

/-- The first return table also excludes a circuit inside a tile. -/
theorem firstVisit_some :
    ∀ (cap bridge : Bool) (level : Fin 4) (right : Bool) (bearing : Fin 4),
      (firstVisit (boundary cap bridge) interface 16 ⟨level,right,bearing⟩).isSome = true := by
  decide +kernel

/-- A boundary entry is tagged by whether its direction agrees with
the alternating orientation of strands. -/
def inwardTag (index : Nat) (bottom right : Bool) : Bool :=
  (((index + if right then 1 else 0)%2) == 0) != bottom

def outwardTag (index : Nat) (bottom right : Bool) : Bool :=
  (((index + if right then 1 else 0)%2) == 0) == bottom

def switchTag (index : Nat) (cap : Bool) : Bool :=
  (index%2 == 0) != cap

theorem effectiveCap_tag (index : Nat) (cap bridge bottom right : Bool) :
    effectiveCap cap bridge bottom right =
      if bridge && inwardTag index bottom right == switchTag index cap then !cap else cap := by
  have parity : (index+1)%2 = 0 ↔ ¬ index%2 = 0 := by omega
  by_cases even : index%2 = 0
  · have odd : ¬ (index+1)%2 = 0 := fun h => parity.mp h even
    cases cap <;> cases bridge <;> cases bottom <;> cases right <;>
      simp [effectiveCap,inwardTag,switchTag,even,odd]
  · have odd := parity.mpr even
    cases cap <;> cases bridge <;> cases bottom <;> cases right <;>
      simp [effectiveCap,inwardTag,switchTag,even,odd]

theorem route_preserves_tag (index : Nat) (turnback bottom right : Bool) :
    outwardTag index (if turnback then bottom else !bottom) (if turnback then !right else right) =
      inwardTag index bottom right := by
  have parity : (index+1)%2 = 0 ↔ ¬ index%2 = 0 := by omega
  by_cases even : index%2 = 0
  · have odd : ¬ (index+1)%2 = 0 := fun h => parity.mp h even
    cases turnback <;> cases bottom <;> cases right <;> simp [outwardTag,inwardTag,even,odd]
  · have odd := parity.mpr even
    cases turnback <;> cases bottom <;> cases right <;> simp [outwardTag,inwardTag,even,odd]

end Jones.RibbonGraph.SaddleTile
