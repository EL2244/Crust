import ConstantNoise.Coins.Reading

/-!
# Exhaustive search for the best score

The candidates are tried in a fixed order, and the first of the best ones is kept. So the result is a function that a loop
computes exactly.
-/

noncomputable section
namespace ConstantNoise
variable {V : Type} {S : Finset V} {m d cap : ℕ}

theorem le_getD_argmax (score : V → ℕ) {l : List V} {v : V} (mem : v ∈ l) (other : V) :
    score v ≤ score ((l.argmax score).getD other) := by
  cases h : l.argmax score with
  | none => simp_all
  | some best => exact List.le_of_mem_argmax mem h

/-- The first number below `m` with the best score. -/
@[irreducible] def bestBelow (score : ℕ → ℕ) (m : ℕ) : ℕ := ((List.range m).argmax score).getD 0

@[simp] theorem bestBelow_zero (score : ℕ → ℕ) : bestBelow score 0 = 0 := by simp [bestBelow]

theorem bestBelow_succ (score : ℕ → ℕ) (m : ℕ) :
    bestBelow score (m + 1) = if score (bestBelow score m) < score m then m else bestBelow score m := by
  simp only [bestBelow, List.range_succ, List.argmax_concat]
  cases h : (List.range m).argmax score with
  | none => simp_all
  | some best => exact apply_ite (Option.getD · 0) _ _ _

theorem le_bestBelow (score : ℕ → ℕ) {i : ℕ} (lt : i < m) : score i ≤ score (bestBelow score m) := by
  rw [bestBelow]
  exact le_getD_argmax score (List.mem_range.2 lt) 0

/-- An element of `S` with the best score. -/
@[irreducible] def argmaxIn (S : Finset V) (h : S.Nonempty) (score : V → ℕ) : V := (S.toList.argmax score).getD h.choose

theorem le_argmaxIn (h : S.Nonempty) (score : V → ℕ) {v : V} (mem : v ∈ S) : score v ≤ score (argmaxIn S h score) := by
  rw [argmaxIn]
  exact le_getD_argmax score (Finset.mem_toList.2 mem) _

/-- It can be found by numbering the elements. -/
theorem argmaxIn_eq (h : S.Nonempty) (score : V → ℕ) {element : ℕ → V}
    (numbers : ∀ i < S.card, element i = S.toList.getD i h.choose) :
    argmaxIn S h score = element (bestBelow (fun i => score (element i)) S.card) := by
  have listed : S.toList = (List.range S.card).map element := List.ext_getElem (by simp) fun i lt _ => by
    rw [List.getElem_map, List.getElem_range, numbers i (S.length_toList ▸ lt), List.getElem_eq_getD]
  have map (l : List ℕ) : (l.map element).argmax score = (l.argmax fun i => score (element i)).map element := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.argmax_cons, List.argmax_cons, ih]
      cases l.argmax (fun i => score (element i)) <;> simp [apply_ite (Option.map element)]
  rw [argmaxIn, bestBelow, listed, map]
  cases e : (List.range S.card).argmax (fun i => score (element i)) with
  | none => simp [h.ne_empty] at e
  | some best => rfl

/-- A vector that satisfies as many of the equations as possible. -/
def bestVector (equations : Fin cap → Equation d) : Str d := bin d (bestBelow (fun i => agreement equations (bin d i)) (2 ^ d))

theorem bestVector_eq {equations : Fin cap → Equation d} {z : Str d}
    (h : ∀ z' ∈ Finset.univ, z' ≠ z → agreement equations z' < agreement equations z) : bestVector equations = z := by
  by_contra ne
  have := le_bestBelow (fun i => agreement equations (bin d i)) (Complexity.num_lt z)
  simp only [Complexity.bin_num] at this
  exact absurd (h _ (Finset.mem_univ _) ne) (not_lt.2 this)

end ConstantNoise
