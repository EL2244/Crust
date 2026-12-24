import MappingClasses.Closed.Realization.Pictures.Cancellation

/-!
# A surface with a long boundary has large area

Give each *turn* of a reduced word, that is, each pair of consecutive letters, a score between `-1` and `1`, which
changes sign when the turn is taken backwards. The total is a quasimorphism of Brooks: it is additive up to an error of
`3`, since a product differs from its factors only at the centre of a tripod. Summed over the triangles of a surface,
the errors bound the score of its boundary in terms of its Euler characteristic.
-/

noncomputable section

namespace MappingClasses

open FreeGroup Orbifold
open scoped commutatorElement

namespace Pictures

variable {α G : Type} [Group G]

/-- `R` is a homomorphism up to an error of `3`. -/
structure IsQuasi (R : G → ℤ) : Prop where
  inv : ∀ x, R x⁻¹ = -R x
  le : ∀ x y, R x + R y ≤ R (x * y) + 3

section Brooks

variable {t : α × Bool → α × Bool → ℤ}

/-- The total score of the turns of a word. -/
private def score (t : α × Bool → α × Bool → ℤ) : List (α × Bool) → ℤ
  | x :: y :: w => t x y + score t (y :: w)
  | _ => 0

private theorem score_append (small : ∀ x y, |t x y| ≤ 1) :
    ∀ u v, |score t (u ++ v) - score t u - score t v| ≤ 1
  | [], _ => by simp [score]
  | [_], [] => by simp [score]
  | [x], y :: _ => by simpa [score] using small x y
  | _ :: y :: u, v => by simpa [score] using score_append small (y :: u) v

private theorem score_concat (x y : α × Bool) : ∀ u, score t (u ++ [x] ++ [y]) = score t (u ++ [x]) + t x y
  | [] => by simp [score]
  | [_] => by simp [score]
  | _ :: z :: u => by simpa [score, add_assoc] using score_concat x y (z :: u)

private theorem score_invRev (odd : ∀ x y, t (y.1, !y.2) (x.1, !x.2) = -t x y) : ∀ w, score t (invRev w) = -score t w
  | [] => rfl
  | [_] => rfl
  | x :: y :: w => by
    have cons (x : α × Bool) (w) : invRev (x :: w) = invRev w ++ [(x.1, !x.2)] := invRev_cons
    rw [cons, cons, score_concat, ← cons, score_invRev odd (y :: w), odd, score]
    omega

/-- Two reduced words and their product form a tripod. -/
private theorem exists_tripod [DecidableEq α] {u v : List (α × Bool)} (hu : IsReduced u) (hv : IsReduced v) :
    ∃ a c b, u = a ++ c ∧ v = invRev c ++ b ∧ reduce (u ++ v) = a ++ b := by
  induction u with
  | nil => exact ⟨[], [], v, rfl, rfl, hv.reduce_eq⟩
  | cons x u ih =>
    obtain ⟨a, c, b, rfl, rfl, eq⟩ := ih hu.tail
    rw [List.cons_append, reduce_cons, eq]
    match a, b with
    | [], [] => exact ⟨[x], c, [], rfl, rfl, rfl⟩
    | [], y :: b =>
      by_cases cancel : y = (x.1, !x.2)
      · exact ⟨[], x :: c, b, rfl, by simp [invRev, cancel], ite_eq_left cancel⟩
      · exact ⟨[x], c, y :: b, rfl, rfl, ite_eq_right cancel⟩
    | y :: a, b =>
      exact ⟨x :: y :: a, c, b, rfl, rfl, ite_eq_right fun h => by simpa [h] using (isReduced_cons_cons.1 hu).1⟩

/-- The total score is a quasimorphism. On a word whose turns all score `s = ±1`, it is `s` times their number. -/
theorem exists_isQuasi (small : ∀ x y, |t x y| ≤ 1) (odd : ∀ x y, t (y.1, !y.2) (x.1, !x.2) = -t x y) :
    ∃ R : FreeGroup α → ℤ, IsQuasi R ∧ ∀ (ℓ : ℕ → α × Bool) s, s ≠ 0 → (∀ m, t (ℓ m) (ℓ (m + 1)) = s) →
      ∀ n : ℕ, R (spell (n + 1) fun m => mk [ℓ m]) = s * n := by
  classical
  refine ⟨fun g => score t g.toWord, ⟨fun g => by rw [toWord_inv, score_invRev odd], fun g h => ?_⟩,
    fun ℓ s ne turn n => ?_⟩
  · obtain ⟨a, c, b, hg, hh, eq⟩ := exists_tripod (isReduced_toWord (x := g)) (isReduced_toWord (x := h))
    have := abs_le.1 (score_append small a c)
    have := abs_le.1 (score_append small (invRev c) b)
    have := abs_le.1 (score_append small a b)
    have := score_invRev odd c
    rw [toWord_mul, eq, hg, hh]
    omega
  suffices ∀ i, IsReduced ((List.range' i (n + 1)).map ℓ) ∧ score t ((List.range' i (n + 1)).map ℓ) = s * n by
    simp only [spell_mk, toWord_mk, List.range_eq_range', (this 0).1.reduce_eq, (this 0).2]
  induction n with
  | zero => exact fun i => ⟨.singleton, by simp [score]⟩
  | succ n ih =>
    refine fun i => ⟨isReduced_cons_cons.2 ⟨fun same => ?_, (ih (i + 1)).1⟩, ?_⟩
    · have := odd (ℓ i) (ℓ (i + 1))
      refine Bool.ne_not.1 fun differ => ?_
      rw [show ((ℓ (i + 1)).1, !(ℓ (i + 1)).2) = ℓ i from Prod.ext same.symm differ.symm,
        show ((ℓ i).1, !(ℓ i).2) = ℓ (i + 1) from Prod.ext same (by simp [differ]), turn] at this
      omega
    · refine (congrArg₂ (· + ·) (turn i) (ih (i + 1)).2).trans ?_
      push_cast
      ring

end Brooks

namespace IsQuasi

variable {R : G → ℤ} (h : IsQuasi R)
include h

theorem one : R 1 = 0 := by
  have := h.inv 1
  rw [inv_one] at this
  omega

theorem conj (u : G) : IsQuasi fun x => R (u * x * u⁻¹) :=
  ⟨fun x => by simpa [mul_assoc] using h.inv (u * x * u⁻¹),
    fun x y => by simpa [mul_assoc] using h.le (u * x * u⁻¹) (u * y * u⁻¹)⟩

theorem pow_le (x : G) (n : ℕ) : R (x ^ (n + 1)) ≤ R x + n * (R x + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := h.le (x ^ (n + 1) * x) x⁻¹
    rw [h.inv, mul_inv_cancel_right, ← pow_succ] at this
    push_cast
    linarith

/-- If the powers of `x` gain `a` in each step, then each conjugate of `x` scores nearly as much. -/
theorem le_of_isConj {x y : G} {a : ℤ} (grows : ∀ n : ℕ, n * a ≤ R (x ^ n) + 1) (conj : IsConj x y) : a ≤ R y + 3 := by
  obtain ⟨u, rfl⟩ := isConj_iff.1 conj
  have := h.pow_le (u * x * u⁻¹) 7
  have := grows 8
  have := h.le u (x ^ 8)
  have := h.le (u * x ^ 8) u⁻¹
  have := h.inv u
  simp only [conj_pow, Nat.reduceAdd] at *
  omega

/-- **The area bound.** The boundary circles of a surface of genus `g` have the lengths `a j`, as measured by `R`. If
`N > 0` of them are not trivial, their total length is less than `6 (N + 2g - 1)`. -/
theorem sum_le {σ : Shape} {x : ℕ → G} {Y : Letter → G} (spans : Spans σ x Y) {a : ℕ → ℕ}
    (grows : ∀ j (n : ℕ), n * a j ≤ R (x j ^ n) + 1) (trivial : ∀ j, a j = 0 → x j = 1) {i : ℕ} (hi : i ∈ σ.holes)
    (pos : a i ≠ 0) :
    ∑ j ∈ σ.holes.toFinset, a j + 8 ≤ 6 * (σ.holes.toFinset.filter (a · ≠ 0)).card + 12 * σ.genus := by
  classical
  -- Put the base point on the circle `i`. If every non-trivial element is charged `3`, the score is superadditive.
  obtain ⟨u, based⟩ := isConj_iff.1 (spans.conj i hi).symm
  let S (y : G) : ℤ := if y = 1 then 0 else R (u * y * u⁻¹) - 3
  have super (y z : G) : S y + S z ≤ S (y * z) := by
    by_cases hy : y = 1
    · simp [S, hy]
    by_cases hz : z = 1
    · simp [S, hz]
    have := (h.conj u).le y z
    have := (h.conj u).one
    simp only [S, ite_eq_right hy, ite_eq_right hz]
    split_ifs with eq
    exacts [by simp only [eq] at *; omega, by omega]
  have opposite (y : G) : S y + S y⁻¹ = if y = 1 then 0 else -6 := by
    have := (h.conj u).inv y
    simp only [S, inv_eq_one]
    split_ifs <;> omega
  -- Each handle costs at most `12`.
  have handles (g : ℕ) : -12 * g ≤ S ((List.range g).map fun i => ⁅Y (.a i), Y (.b i)⁆).prod := by
    induction g with
    | zero => simp [S]
    | succ g ih =>
      rw [List.prod_range_succ, commutatorElement_def]
      refine le_trans ?_ (super ..)
      have := super (Y (.a g)) (Y (.b g))
      have := super (Y (.a g) * Y (.b g)) (Y (.a g))⁻¹
      have := super (Y (.a g) * Y (.b g) * (Y (.a g))⁻¹) (Y (.b g))⁻¹
      have first := opposite (Y (.a g))
      have second := opposite (Y (.b g))
      split_ifs at first second <;> omega
  have list (L : List G) (z : G) : (L.map S).sum + S z ≤ S (L.prod * z) := by
    induction L with
    | nil => simp
    | cons y L ih =>
      have := super y (L.prod * z)
      simp only [List.map_cons, List.sum_cons, List.prod_cons, mul_assoc]
      omega
  -- The factors of a non-trivial relation score at most `-6` in all.
  have closed (L : List G) (z : G) (one : L.prod * z = 1) (some : ∃ y ∈ L, y ≠ 1) : (L.map S).sum + S z ≤ -6 := by
    induction L with
    | nil => simp at some
    | cons y L ih =>
      rw [List.prod_cons, mul_assoc] at one
      by_cases hy : y = 1
      · simpa [hy, show S 1 = 0 from ite_eq_left rfl] using ih (by simpa [hy] using one) (by simpa [hy] using some)
      have := eq_inv_of_mul_eq_one_right one ▸ list L z
      have := (opposite y).trans (ite_eq_right hy)
      simp only [List.map_cons, List.sum_cons]
      omega
  have nontrivial {j} (hj : j ∈ σ.holes) : Y (.x j) = 1 ↔ a j = 0 := by
    refine ⟨fun eq => ?_, fun zero => isConj_one_right.1 (trivial j zero ▸ spans.conj j hj)⟩
    have := grows j 2
    rw [show x j = 1 from isConj_one_left.1 (eq ▸ spans.conj j hj), one_pow, h.one] at this
    omega
  -- A non-trivial circle scores at least its length less `6`, and the circle `i` at least its length less `4`.
  have each : ∀ j ∈ σ.holes.toFinset,
      (a j : ℤ) + (if j = i then 2 else 0) ≤ S (Y (.x j)) + 6 * if a j ≠ 0 then 1 else 0 := fun j hj => by
    rw [List.mem_toFinset] at hj
    have := h.le_of_isConj (grows j) ((spans.conj j hj).trans (isConj_iff.2 ⟨u, rfl⟩))
    have first := grows i 1
    rw [pow_one, ← based] at first
    simp only [S, nontrivial hj]
    split_ifs <;> subst_vars <;> omega
  have total := closed _ _ spans.relator ⟨_, List.mem_map_of_mem hi, mt (nontrivial hi).1 pos⟩
  have sum := Finset.sum_le_sum each
  have := handles σ.genus
  rw [List.map_map, ← List.sum_toFinset _ σ.nodup] at total
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', List.mem_toFinset, hi, ite_true, ← Finset.mul_sum,
    Finset.sum_boole, ← Nat.cast_sum, Function.comp_def] at sum total
  omega

end IsQuasi

end Pictures

end MappingClasses
