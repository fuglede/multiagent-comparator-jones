import Proofs.BraidCubeDifferential

namespace Jones.Khovanov.BraidCubeStates

open BraidCubeDifferential SmoothingOrientation CubeSigns

def bitVectors : (m : Nat) → List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m + 1 => (bitVectors m).flatMap fun tail => [Fin.cases false tail, Fin.cases true tail]

theorem mem_bitVectors (m : Nat) (bits : Fin m → Bool) : bits ∈ bitVectors m := by
  induction m with
  | zero =>
    simp only [bitVectors, List.mem_singleton]
    funext j
    exact j.elim0
  | succ m ih =>
    apply List.mem_flatMap.mpr
    refine ⟨bits ∘ Fin.succ, ih _, ?_⟩
    have recon : Fin.cases (bits 0) (bits ∘ Fin.succ) = bits := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    cases hb : bits 0
    · exact List.mem_cons.mpr (.inl (by simpa only [hb] using recon.symm))
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (by simpa only [hb] using recon.symm)))

theorem bitVectors_nodup (m : Nat) : (bitVectors m).Nodup := by
  induction m with
  | zero => simp [bitVectors]
  | succ m ih =>
    simp only [bitVectors]
    refine List.pairwise_flatten.mpr ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hl
      apply List.pairwise_cons.mpr
      refine ⟨?_, by simp⟩
      intro g hg he
      obtain rfl := List.mem_singleton.mp hg
      exact Bool.false_ne_true (congrFun he 0)
    · apply List.pairwise_map.mpr
      refine ih.imp ?_
      intro f g ne a ha b hb eq
      have hf : ∀ i : Fin m, a i.succ = f i := by
        rcases List.mem_cons.mp ha with rfl | ha
        · intro i; rfl
        · obtain rfl := List.mem_singleton.mp ha
          intro i; rfl
      have hg : ∀ i : Fin m, b i.succ = g i := by
        rcases List.mem_cons.mp hb with rfl | hb
        · intro i; rfl
        · obtain rfl := List.mem_singleton.mp hb
          intro i; rfl
      exact ne (funext fun i => (hf i).symm.trans ((congrFun eq _).trans (hg i)))

def height (bits : Fin m → Bool) : Nat := (List.ofFn bits).count true

private theorem height_cons (b : Bool) (tail : Fin m → Bool) :
    height (Fin.cases b tail) = height tail + if b then 1 else 0 := by
  cases b <;> simp [height]

private theorem resolved_cons (c : Crossing n) (tail : BraidWord n) (b : Bool) (bits : Bits tail) :
    resolved (c :: tail) (Fin.cases b bits) =
      (c.index, (match c.sign with
        | .positive => if b then .capCup else .vertical
        | .negative => if b then .vertical else .capCup)) :: resolved tail bits := by
  cases hs : c.sign <;> cases b <;>
    simp [resolved, rows, smoothing, toRouting, Function.comp_def, hs] <;> rfl

/-- The state enumeration from the braid differential, with cube height,
agrees with the state enumeration used for the Euler normalization. -/
theorem state_table (word : BraidWord n) :
    (bitVectors word.length).map (fun bits => (resolved word bits, height bits)) = cubeStates word := by
  induction word with
  | nil => rfl
  | cons c tail ih =>
    simp only [List.length_cons, bitVectors, List.map_flatMap, cubeStates, ← ih,
      List.flatMap_map]
    congr 1
    funext bits
    cases hs : c.sign <;> simp [height_cons, resolved_cons, hs]

def generators (word : BraidWord n) : List (Enhancement word) :=
  (bitVectors word.length).flatMap fun bits => (markedColorings word bits).map (bits, ·)

theorem mem_generators (word : BraidWord n) (x : Enhancement word) :
    x ∈ generators word ↔ Valid word x := by
  obtain ⟨bits, color⟩ := x
  constructor
  · intro hm
    obtain ⟨b, _, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨l, hl, h⟩ := List.mem_map.mp hm
    cases h
    exact (mem_markedColorings _ _ _).mp hl
  · intro h
    exact List.mem_flatMap.mpr ⟨bits, mem_bitVectors _ _, List.mem_map_of_mem
      ((mem_markedColorings _ _ _).mpr h)⟩

theorem generators_nodup (word : BraidWord n) : (generators word).Nodup := by
  apply List.pairwise_flatten.mpr
  constructor
  · intro l hl
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hl
    exact List.pairwise_map.mpr ((markedColorings_nodup word bits).imp
      (fun ne eq => ne (congrArg Prod.snd eq)))
  · apply List.pairwise_map.mpr
    refine (bitVectors_nodup word.length).imp ?_
    intro x y ne a ha b hb eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst eq)

private theorem count_raise (ports : List (Fin m)) (bits : Fin m → Bool) (i : Fin m)
    (hi : bits i = false) :
    ports.countP (raise bits i) = ports.countP bits + ports.count i := by
  induction ports with
  | nil => simp
  | cons a rest ih =>
    by_cases h : a = i
    · subst a
      simp [raise, hi, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · have ha : raise bits i a = bits a := by simp [raise, h]
      simp [List.countP_cons, ha, h, ih, Nat.add_assoc, Nat.add_comm]

theorem height_raise {bits : Fin m → Bool} {i : Fin m} (hi : bits i = false) :
    height (raise bits i) = height bits + 1 := by
  have asList (f : Fin m → Bool) : height f = (List.finRange m).countP f := by
    have mapped : (List.finRange m).map f = List.ofFn f := by
      simp [List.finRange, Function.comp_def]
    rw [height, ← mapped, List.count_eq_countP, List.countP_map]
    congr 1
  rw [asList, asList, count_raise _ _ _ hi,
    (List.nodup_iff_count_of_mem.mp (List.nodup_finRange m)) i (by simp)]

theorem homological_edge (word : BraidWord n) (i : Fin word.length)
    {x y : Enhancement word} (h : y ∈ edge word i x) :
    homologicalDegree word (height y.1) = homologicalDegree word (height x.1) + 1 := by
  obtain ⟨hi, hy⟩ := edge_raises word i h
  rw [hy, height_raise hi]
  unfold homologicalDegree
  omega

end Jones.Khovanov.BraidCubeStates
