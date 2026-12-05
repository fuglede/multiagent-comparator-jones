import Proofs.BoundaryMatchingTransfer

/-!
# Boundary matchings on six strands

The 132 noncrossing pairings of twelve boundary points index a finite
smoothing model. The diagram and transition tables are checked directly
against the defining component fold for one row and for closure.
-/

namespace Jones.TL₆

open BoundaryMatchingTransfer ComponentFrontier

abbrev Matching := Fin 132
abbrev Smoothing := BoundaryMatchingTransfer.Smoothing 5

-- A pair fits in one byte, with one endpoint in each nibble.
-- The top endpoints run left to right, then the bottom endpoints right to left.
private def identityIndex : Fin 132 := 131

private def pairCodes : Array Nat := #[
  205163983024656, 186609724305936, 205091505451536, 186400344650256, 167846085931536, 205163699909136,
  186609441190416, 205090687562256, 205018209989136, 186398991987216, 167844733268496, 186326514414096,
  167635353612816, 149081094894096, 205163981918736, 186609723200016, 205091504345616, 186400343544336,
  167846084825616, 205163696714256, 186609437995536, 205163413598736, 186609154880016, 205090682278416,
  205018204705296, 205090399162896, 205017386816016, 204944909242896, 186398984614416, 167844725895696,
  186326507041296, 167635346240016, 149081087521296, 186398701498896, 167844442780176, 186325689152016,
  186253211578896, 167633993576976, 149079734858256, 167561516003856, 148870355202576, 130316096483856,
  205163983020336, 186609724301616, 205091505447216, 186400344645936, 167846085927216, 205163699904816,
  186609441186096, 205090687557936, 205018209984816, 186398991982896, 167844733264176, 186326514409776,
  167635353608496, 149081094889776, 205163981906256, 186609723187536, 205091504333136, 186400343531856,
  167846084813136, 205163980800336, 186609722081616, 205091503227216, 186400342425936, 167846083707216,
  205163696693616, 186609437974896, 205163413578096, 186609154859376, 205163695587696, 186609436868976,
  205163410383216, 186609151664496, 205163127267696, 186608868548976, 205090682249616, 205018204676496,
  205090399134096, 205017386787216, 204944909214096, 205090681143696, 205018203570576, 205090395939216,
  205090112823696, 205017381503376, 204944903930256, 205017098387856, 204944086040976, 204871608467856,
  186398984577456, 167844725858736, 186326507004336, 167635346203056, 149081087484336, 186398701461936,
  167844442743216, 186325689115056, 186253211541936, 167633993540016, 149079734821296, 167561515966896,
  148870355165616, 130316096446896, 186398983471536, 167844724752816, 186326505898416, 167635345097136,
  149081086378416, 186398698267056, 167844439548336, 186398415151536, 167844156432816, 186325683831216,
  186253206258096, 186325400715696, 186252388368816, 186179910795696, 167633986167216, 149079727448496,
  167561508594096, 148870347792816, 130316089074096, 167633703051696, 149079444332976, 167560690704816,
  167488213131696, 148868995129776, 130314736411056, 148796517556656, 130105356755376, 111551098036656]

private def capTransitions : Array Nat := #[
  1, 2, 1, 4, 1, 0, 3, 0, 6, 3, 5, 6, 0, 5, 0,
  4, 7, 8, 7, 2, 0, 6, 9, 6, 0, 11, 12, 11, 14, 0,
  10, 13, 10, 18, 2, 15, 18, 10, 15, 16, 17, 22, 0, 14, 17,
  14, 19, 20, 19, 22, 10, 18, 21, 18, 24, 16, 23, 24, 18, 23,
  0, 22, 25, 26, 25, 4, 18, 24, 27, 24, 29, 30, 29, 32, 29,
  28, 31, 28, 34, 31, 33, 34, 28, 33, 28, 32, 35, 36, 35, 30,
  28, 34, 37, 34, 28, 39, 40, 39, 46, 28, 38, 41, 38, 56, 30,
  43, 44, 43, 50, 0, 42, 45, 42, 66, 2, 47, 56, 38, 47, 48,
  49, 60, 28, 46, 49, 51, 66, 42, 51, 52, 53, 70, 0, 50, 53,
  55, 72, 10, 46, 52, 46, 57, 58, 57, 60, 38, 56, 59, 56, 62,
  48, 61, 62, 56, 61, 28, 60, 63, 64, 63, 32, 56, 62, 65, 62,
  50, 67, 68, 67, 70, 42, 66, 69, 66, 74, 52, 71, 74, 66, 71,
  54, 73, 78, 56, 70, 0, 70, 75, 76, 75, 4, 66, 74, 77, 74,
  10, 72, 79, 80, 74, 14, 56, 78, 81, 82, 16, 60, 74, 80, 83,
  85, 86, 85, 88, 85, 84, 87, 84, 90, 87, 89, 90, 84, 89, 84,
  88, 91, 92, 91, 86, 84, 90, 93, 90, 84, 95, 96, 95, 98, 84,
  94, 97, 94, 102, 86, 99, 102, 94, 99, 100, 101, 106, 84, 98, 101,
  98, 103, 104, 103, 106, 94, 102, 105, 102, 108, 100, 107, 108, 102, 107,
  84, 106, 109, 110, 109, 88, 102, 108, 111, 108, 113, 114, 113, 116, 113,
  112, 115, 112, 118, 115, 117, 118, 112, 117, 112, 116, 119, 120, 119, 114,
  112, 118, 121, 118, 112, 123, 124, 123, 126, 123, 122, 125, 122, 128, 125,
  127, 128, 122, 127, 122, 126, 129, 130, 129, 124, 122, 128, 131, 128, 122,
  133, 134, 133, 152, 112, 132, 135, 132, 180, 114, 137, 138, 137, 156, 84,
  136, 139, 136, 190, 86, 141, 142, 141, 162, 122, 140, 143, 140, 208, 124,
  145, 146, 145, 166, 0, 144, 147, 144, 218, 2, 149, 150, 149, 168, 28,
  148, 151, 148, 222, 30, 153, 180, 132, 153, 154, 155, 184, 112, 152, 155,
  157, 190, 136, 157, 158, 159, 194, 84, 156, 159, 161, 196, 94, 152, 158,
  163, 208, 140, 163, 164, 165, 212, 122, 162, 165, 167, 218, 144, 167, 170,
  169, 222, 148, 169, 174, 171, 226, 0, 166, 171, 173, 228, 10, 162, 170,
  175, 230, 28, 168, 175, 177, 232, 38, 152, 174, 179, 234, 42, 156, 170,
  152, 181, 182, 181, 184, 132, 180, 183, 180, 186, 154, 185, 186, 180, 185,
  112, 184, 187, 188, 187, 116, 180, 186, 189, 186, 156, 191, 192, 191, 194,
  136, 190, 193, 190, 198, 158, 195, 198, 190, 195, 160, 197, 202, 180, 194,
  84, 194, 199, 200, 199, 88, 190, 198, 201, 198, 94, 196, 203, 204, 198,
  98, 180, 202, 205, 206, 100, 184, 198, 204, 207, 162, 209, 210, 209, 212,
  140, 208, 211, 208, 214, 164, 213, 214, 208, 213, 122, 212, 215, 216, 215,
  126, 208, 214, 217, 214, 166, 219, 220, 219, 226, 144, 218, 221, 218, 236,
  168, 223, 224, 223, 230, 148, 222, 225, 222, 246, 170, 227, 236, 218, 227,
  172, 229, 240, 208, 226, 174, 231, 246, 222, 231, 176, 233, 250, 180, 230,
  178, 235, 252, 190, 226, 0, 226, 237, 238, 237, 4, 218, 236, 239, 236,
  10, 228, 241, 242, 236, 14, 208, 240, 243, 244, 16, 212, 236, 242, 245,
  28, 230, 247, 248, 247, 32, 222, 246, 249, 246, 38, 232, 251, 254, 246,
  42, 234, 253, 258, 236, 46, 180, 250, 255, 256, 48, 184, 246, 254, 257,
  50, 190, 252, 259, 260, 52, 194, 236, 258, 261, 54, 196, 240, 254, 260]

private def closureCounts : Array Nat := #[
  3, 2, 2, 1, 2, 4, 3, 3, 2, 2, 3, 1, 2, 1, 2, 1, 3, 2, 1, 3, 2, 2, 1, 4,
  3, 3, 4, 5, 3, 2, 2, 1, 2, 2, 1, 3, 4, 2, 1, 3, 2, 1, 2, 3, 1, 2, 1, 3,
  4, 2, 1, 3, 2, 2, 1, 2, 1, 2, 2, 3, 2, 2, 1, 1, 2, 3, 2, 3, 1, 2, 3, 2,
  2, 1, 1, 2, 3, 2, 2, 3, 4, 2, 1, 1, 2, 2, 3, 1, 2, 1, 4, 3, 3, 2, 3, 3,
  2, 4, 5, 3, 2, 4, 3, 2, 3, 4, 2, 3, 2, 2, 3, 3, 2, 3, 4, 2, 3, 2, 4, 3,
  5, 4, 3, 3, 4, 4, 3, 5, 4, 4, 5, 6]

private def endpoint (i : Nat) : Endpoint :=
  if i < 6 then (false,i) else (true,11-i)

/-- Decode the six arcs of a boundary matching. -/
def diagram (m : Matching) : Diagram :=
  let code := pairCodes.getD m.val 0
  (List.range 6).map fun i =>
    let pair := (code / 256^i) % 256
    [endpoint (pair % 16),endpoint (pair / 16)]

/-- Vertical smoothings act as the identity. Cap-and-cup smoothings
lookup the next matching and the number of completed circles. -/
def appendSmoothing (m : Matching) (s : Smoothing) : Nat × Matching :=
  if s.2 then
    let entry := capTransitions.getD (5*m.val + s.1.val) 0
    (entry % 2,⟨(entry / 2) % 132,Nat.mod_lt _ (by decide)⟩)
  else (0,m)

/-- The number of circles after identifying top and bottom endpoints. -/
def closes (m : Matching) : Nat := closureCounts.getD m.val 0

private def rowCheck (r : Nat) (cs : Components) (m : Matching) (s : Smoothing) : Bool :=
  let next := appendSmoothing m s
  decide ((sortComponents (advance 5 r s.1 s.routing cs)).Perm
    (sortComponents (boundary (r+1) (diagram next.2) ++ List.replicate next.1 [])))

private def checkBoth (test : Smoothing → Bool) : Bool :=
  (List.finRange 5).all fun i => test (i,false) && test (i,true)

private theorem checkedBoth (test : Smoothing → Bool) (passed : checkBoth test = true) (s : Smoothing) :
    test s = true := by
  obtain ⟨i,flag⟩ := s
  have both : test (i,false) = true ∧ test (i,true) = true := by
    simpa only [Bool.and_eq_true] using List.all_eq_true.mp passed i (List.mem_finRange i)
  cases flag
  · exact both.1
  · exact both.2

private theorem firstRow (s : Smoothing) :
    LayoutEq (advance 5 0 s.1 s.routing (frontier 5 0))
      (boundary 1 (diagram (appendSmoothing identityIndex s).2) ++
        List.replicate (appendSmoothing identityIndex s).1 []) :=
  LayoutEq.of_sorted_perm (of_decide_eq_true
    (checkedBoth (rowCheck 0 (frontier 5 0) identityIndex) (by decide +kernel) s))

private def checkNext (m : Matching) : Bool := checkBoth (rowCheck 1 (boundary 1 (diagram m)) m)

set_option maxHeartbeats 1500000 in
private theorem allRows : (List.finRange 132).all checkNext = true := by decide +kernel

private theorem nextRow (m : Matching) (s : Smoothing) :
    LayoutEq (advance 5 1 s.1 s.routing (boundary 1 (diagram m)))
      (boundary 2 (diagram (appendSmoothing m s).2) ++ List.replicate (appendSmoothing m s).1 []) :=
  LayoutEq.of_sorted_perm (of_decide_eq_true
    (checkedBoth _ (List.all_eq_true.mp allRows m (List.mem_finRange m)) s))

private def checkClosure (m : Matching) : Bool :=
  ((closeEdges 5 1).foldl joinComponents (boundary 1 (diagram m))).length == closes m

private theorem allClosures : (List.finRange 132).all checkClosure = true := by decide +kernel

/-- A certified six-strand smoothing transfer. -/
def model : Model 5 Matching where
  identity := identityIndex
  diagram := diagram
  appendSmoothing := appendSmoothing
  closes := closes
  empty := by decide +kernel
  firstRow := firstRow
  nextRow := nextRow
  closure := fun m => beq_iff_eq.mp (List.all_eq_true.mp allClosures m (List.mem_finRange m))

private theorem closureBounds : (List.finRange 132).all (fun m => decide (0 < closes m ∧ closes m ≤ 6)) = true := by
  decide +kernel

theorem closes_bounds (m : Matching) : 0 < closes m ∧ closes m ≤ 6 :=
  of_decide_eq_true (List.all_eq_true.mp closureBounds m (List.mem_finRange m))

theorem appendSmoothing_loops_le_one (m : Matching) (s : Smoothing) : (appendSmoothing m s).1 ≤ 1 := by
  unfold appendSmoothing
  split
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
  · exact Nat.zero_le _

end Jones.TL₆
