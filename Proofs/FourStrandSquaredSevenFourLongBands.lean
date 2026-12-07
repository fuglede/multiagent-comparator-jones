import Proofs.FourStrandSquaredSevenFiveLongPositions

/-! Capped signed templates and paired trace-band tests for short positions. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- Prefix reflection reverses and negates the first six signed exponents. -/
def sevenSquaredReflectPrefix : List Int → List Int
  | [a,b,c,d,e,f,g] => [-f,-e,-d,-c,-b,-a,g]
  | w => w

private theorem cap_neg (cap : Nat) (n : Int) :
    capSquaredExponent cap (-n) = -capSquaredExponent cap n := by
  unfold capSquaredExponent
  omega

/-- A unit-Jones candidate passes both capped bands, including the band of
its reflected seed. -/
theorem sevenSquaredPackedBandPair_of_unitJones (width : Nat)
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true) (hg : g.second=false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩=oneCoefficient) :
    let w := ([a,b,c,d,e,f,g].map KernelRun.signedCopies).map
      (capSquaredExponent ((width+3)/2))
    ((!sevenSquaredPackedBandReject width w) &&
      (!sevenSquaredPackedBandReject width (sevenSquaredReflectPrefix w))) = true := by
  let seed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
  have next {r s : KernelRun} {side : Bool} (hr : r.second=side) (hs : s.second= !side) :
      r.second ≠ s.second := by cases side <;> simp [hr,hs]
  have alt : Alternating a [b,c,d,e,f,g] :=
    .next (next ha hb) (.next (next hb hc) (.next (next hc hd)
      (.next (next hd he) (.next (next he hf) (.next (next hf hg) .last)))))
  have ha' : f.dual.second=false := by simp [KernelRun.dual,hf]
  have hb' : e.dual.second=true := by simp [KernelRun.dual,he]
  have hc' : d.dual.second=false := by simp [KernelRun.dual,hd]
  have hd' : c.dual.second=true := by simp [KernelRun.dual,hc]
  have he' : b.dual.second=false := by simp [KernelRun.dual,hb]
  have hf' : a.dual.second=true := by simp [KernelRun.dual,ha]
  have reflectedAlt : Alternating f.dual [e.dual,d.dual,c.dual,b.dual,a.dual,g] :=
    .next (next ha' hb') (.next (next hb' hc') (.next (next hc' hd')
      (.next (next hd' he') (.next (next he' hf') (.next (next hf' hg) .last)))))
  have first := sevenSquaredPackedBandReject_eq_false_of_unitJones width v a b c d e f g alt
    ha hb hc hd he hf hg positive factor unit
  have reflected := sevenSquaredPackedBandReject_eq_false_of_unitJones width seed
    f.dual e.dual d.dual c.dual b.dual a.dual g reflectedAlt ha' hb' hc' hd' he' hf' hg
    (sevenSquaredPrefixReflection_positive a b c d e f g positive) rfl
    (squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit)
  simp only [List.map_cons,List.map_nil,KernelRun.dual_signedCopies,cap_neg] at first reflected ⊢
  simp only [sevenSquaredReflectPrefix,first,reflected,Bool.not_false,Bool.and_self]

/-- At cap three, short runs can have either sign and one or two squares.
All longer runs have capped magnitude three. -/
def sevenSquaredCapThreeChoices (short : List (Fin 7)) (k : Fin 7) : List Int :=
  if k ∈ short then [-2,-1,1,2] else [-3,3]

theorem KernelRun.capThree_eq_of_short (r : KernelRun) (h : r.copies ≤ 2) :
    capSquaredExponent 3 r.signedCopies = r.signedCopies := by
  rw [← KernelRun.capCopies_signedCopies]
  have minCopies : min r.copies 3=r.copies := Nat.min_eq_left (by omega)
  cases r
  simp [KernelRun.capCopies,minCopies]

private theorem capThree_choices (r : KernelRun) (positive : 0 < r.copies) (short : List (Fin 7))
    (k : Fin 7) (bound : if k ∈ short then r.copies ≤ 2 else 3 ≤ r.copies) :
    capSquaredExponent 3 r.signedCopies ∈ sevenSquaredCapThreeChoices short k := by
  by_cases mem : k ∈ short
  · have small : r.copies ≤ 2 := by simpa [mem] using bound
    rw [r.capThree_eq_of_short small,sevenSquaredCapThreeChoices,ite_eq_left mem]
    have sizes : r.copies=1 ∨ r.copies=2 := by omega
    rcases r with ⟨side,sign,n⟩
    change n=1 ∨ n=2 at sizes
    rcases sizes with rfl | rfl <;> cases sign <;> cases side <;> decide
  · have large : 3 ≤ r.copies := by simpa [mem] using bound
    rw [← KernelRun.capCopies_signedCopies,sevenSquaredCapThreeChoices,ite_eq_right mem]
    cases r with
    | mk side sign n =>
      change 3 ≤ n at large
      cases sign <;> simp [KernelRun.capCopies,KernelRun.signedCopies,Sign.exponent,Nat.min_eq_right large]

/-- The actual capped exponents are among the templates for their short positions. -/
theorem sevenSquaredCapThreeTemplate_mem (a b c d e f g : KernelRun) (short : List (Fin 7))
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k ∈ short then r.copies ≤ 2 else 3 ≤ r.copies) :
    ([a,b,c,d,e,f,g].map KernelRun.signedCopies).map (capSquaredExponent 3) ∈
      (sevenSquaredExponentTemplates (sevenSquaredCapThreeChoices short)).map List.ofFn := by
  let r := fun k : Fin 7 => (#v[a,b,c,d,e,f,g])[k.val]
  let w := fun k : Fin 7 => capSquaredExponent 3 (r k).signedCopies
  have mem (k : Fin 7) : r k ∈ [a,b,c,d,e,f,g] := by
    have positions : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [r]
  exact List.mem_map.mpr ⟨w,mem_sevenSquaredExponentTemplates _ _ (fun k =>
    capThree_choices (r k) (positive _ (mem k)) short k (bounds k)),rfl⟩

end Jones.TL₄.FoldKernelTransfer
