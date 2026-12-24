import PolynomialFactoring.Linear.Start

/-!
# No vector space can hide

This is the last argument of Section 14, which completes the proof of Theorem 8.4.

Each round fixes a code of one vector. Either the density of an invariant set squares, or the number of invariant forms
squares and the density loses at most one earlier squaring. Neither can square `log log n` times.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω V B : Type} [Fintype Ω] [AddCommGroup V] [Coding Ω V] [Coding Ω B] {ℓ : ℕ} [Fact ℓ.Prime] {M : Coloring Ω}

/-! ## Passing to the coloring over a tuple -/

section
variable {l : ℕ} {W : Fin l → Ω} [M.Short 280 (Fin l → Ω)] {deep : 0 < M.depth} {b : B}

instance Hides.fix [M.Hides V] : (M.fix W deep).Hides V where
  add := (M.fix_refines W deep).invariantMap Hides.add
  rank_le v := rank_fix.trans_le (M.rk_le_one v W)
  exists_rank_eq :=
    have := @Fintype.ofFinite V (Coding.finite Ω V)
    (M.exists_generic_core V W).imp fun _ h => rank_fix.trans h.2

theorem core_fix : (M.fix W deep).core V b = M.core V (b, W) := by simp only [core, same_over_fix]

variable [Fintype V]

theorem forms_fix : (M.fix W deep).forms V ℓ b = M.forms V ℓ (b, W) := filter_congr fun _ _ => by
  unfold onCore
  simp only [IsForm, core_fix, invariant_fix]

theorem quadric_fix : (M.fix W deep).quadric V ℓ b = M.quadric V ℓ (b, W) :=
  filter_congr fun _ _ => by simp only [IsInvariantPhase, core_fix, invariant_fix]

theorem hasSparseSet_fix {δ : ℝ} : (M.fix W deep).HasSparseSet V ℓ b δ ↔ M.HasSparseSet V ℓ (b, W) δ := by
  simp only [HasSparseSet, quadric_fix, invariant_fix, rk_fix]
end

/-! ## The two sequences -/

/-- The density after `i` squarings, with the factor `1 + ε` of Lemma 14.6 rounded up to `1.1`. -/
def densityAfter (i : ℕ) : ℝ := 0.7 ^ 2 ^ i / 1.1

/-- The least number of forms after a new one has appeared `j` times. -/
def formsAfter : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 ^ 2 ^ j

theorem densityAfter_succ (i : ℕ) : densityAfter (i + 1) = 1.1 * densityAfter i ^ 2 := by
  rw [densityAfter, densityAfter, pow_succ 2, pow_mul]
  ring

theorem densityAfter_succ_le (i : ℕ) : 1.1 * densityAfter (i + 1) ≤ densityAfter i := by
  have le : (0.7 : ℝ) ^ 2 ^ i ≤ 0.7 := pow_le_of_le_one (by norm_num) (by norm_num) (Nat.two_pow_pos i).ne'
  have pos : (0 : ℝ) < 0.7 ^ 2 ^ i := by positivity
  rw [densityAfter_succ, densityAfter]
  generalize (0.7 : ℝ) ^ 2 ^ i = x at le pos
  norm_num
  nlinarith

theorem formsAfter_succ_le {j m : ℕ} (h : formsAfter j ≤ m) : formsAfter (j + 1) ≤ max 2 (m ^ 2) := by
  cases j with
  | zero => exact le_max_left _ _
  | succ j => exact le_max_of_le_right ((pow_mul 2 (2 ^ j) 2).trans_le (Nat.pow_le_pow_left h 2))

theorem slack_sq_lt {i : ℕ} (M : Coloring Ω) (h : rounds Ω ≤ i + 10) : slack Ω ^ 2 < 2 ^ 2 ^ i :=
  (M.slack_pow_lt_size 2).trans_le <| by
    unfold size
    exact_mod_cast card_le_two_pow_two_pow.trans
      (Nat.pow_le_pow_right Nat.two_pos (Nat.pow_le_pow_right Nat.two_pos (by omega)))

variable [Fintype V] [M.Hides V]

/-- The density cannot square `log log n` times, -/
theorem HasSparseSet.lt_rounds {i : ℕ} (h : M.HasSparseSet V ℓ () (densityAfter i)) : i < rounds Ω := by
  have := ten_le_rounds (Ω := Ω)
  by_contra! many
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) (by omega)
  have small : (2 : ℝ) ^ 2 ^ i * 0.7 ^ 2 ^ (i + 1) ≤ 1 := by
    rw [pow_succ' 2, pow_mul, ← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have lt := mul_lt_mul_of_pos_right (M.slack_sq_lt (i := i) (by omega))
    (show (0 : ℝ) < 0.7 ^ 2 ^ (i + 1) by positivity)
  have large := h.one_le
  rw [densityAfter, ← mul_div_assoc, one_le_div (by norm_num)] at large
  exact absurd (large.trans (lt.le.trans small)) (by norm_num)

/-- and neither can the number of forms. -/
theorem lt_rounds_of_forms {j : ℕ} (h : formsAfter j ≤ #(M.forms V ℓ ())) : j < rounds Ω := by
  have := ten_le_rounds (Ω := Ω)
  by_contra! many
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
  have : (2 : ℝ) ^ 2 ^ j ≤ #(M.forms V ℓ ()) := by exact_mod_cast h
  nlinarith [M.slack_sq_lt (i := j) (by omega), M.card_forms_le V ℓ (), M.one_lt_slack]

variable [Module (ZMod ℓ) V]

/-! ## The rounds -/

/-- One round: the density squares, or the number of forms does. -/
theorem HasSparseSet.round {δ : ℝ} (h : M.HasSparseSet V ℓ () δ) (deep : 2 * rounds Ω < M.depth) :
    ∃ M' : Coloring Ω, M'.Hides V ∧ M'.depth + 1 = M.depth ∧
      (M'.HasSparseSet V ℓ () (1.1 * δ ^ 2) ∧ #(M.forms V ℓ ()) ≤ #(M'.forms V ℓ ()) ∨
        M'.HasSparseSet V ℓ () (1.1 * δ) ∧ max 2 (#(M.forms V ℓ ()) ^ 2) ≤ #(M'.forms V ℓ ())) := by
  obtain ⟨t, squares⟩ := h.square (Unit × (Fin (len Ω V) → Ω)) deep.le
  obtain ⟨W, code⟩ := exists_code (Ω := Ω) t
  have := M.determines_of_codes code
  have finer : M.Determines ((), W) () := by determined
  refine ⟨M.fix W (by omega), inferInstance, M.depth_fix W _, ?_⟩
  simp only [hasSparseSet_fix, forms_fix]
  by_cases new : ∃ γ : V →+ V →+ ZMod ℓ, M.IsNewForm () ((), W) γ
  · exact .inr ⟨(h.finer deep.le finer).round_up, new.elim fun _ new => new.card_forms_sq_le finer⟩
  · exact .inl ⟨(squares _ (by determined) (not_exists.1 new)).round_up, finer.card_forms_le V ℓ⟩

variable (M V ℓ) in
/-- One round gives a set to start from. -/
theorem first_round (deep : 2 * rounds Ω < M.depth) : ∃ M' : Coloring Ω, M'.Hides V ∧ M'.depth + 1 = M.depth ∧
    M'.HasSparseSet V ℓ () (densityAfter 0) ∧ #(M.forms V ℓ ()) ≤ #(M'.forms V ℓ ()) := by
  obtain ⟨W, sparse⟩ : ∃ W : Fin (len Ω V) → Ω, M.HasSparseSet V ℓ ((), W) (1.1 * (1 / 2)) := by
    rcases M.exists_start V ℓ with h | ⟨u, h⟩
    · exact (exists_code (Ω := Ω) (0 : V)).imp fun W _ => (h.finer deep.le (by determined)).round_up
    · exact (exists_code (Ω := Ω) u).imp fun W code =>
        (h.finer deep.le (by determined [M.determines_of_codes code])).round_up
  exact ⟨M.fix W (by omega), inferInstance, M.depth_fix W _,
    hasSparseSet_fix.2 (sparse.mono (by norm_num [densityAfter])),
    by rw [forms_fix]; exact (Determines.unit M _ ()).card_forms_le V ℓ⟩

/-- Suppose that the density has squared `i` times and the number of forms `j` times. Within two rounds `i + 2j` grows,
and it stays below `3 * rounds Ω`. -/
theorem depth_le_of_progress (k : ℕ) : ∀ (i j : ℕ) (M : Coloring Ω) [M.Hides V], 3 * rounds Ω ≤ i + 2 * j + k →
    M.HasSparseSet V ℓ () (densityAfter i) → formsAfter j ≤ #(M.forms V ℓ ()) → M.depth ≤ 2 * rounds Ω + 2 * k := by
  induction k with
  | zero =>
    intro i j M _ h sparse forms
    have := sparse.lt_rounds
    have := lt_rounds_of_forms forms
    omega
  | succ k ih =>
    intro i j M _ h sparse forms
    by_contra! deep
    obtain ⟨M', _, depth, ⟨sparse', forms'⟩ | ⟨sparse', forms'⟩⟩ := sparse.round (by omega)
    · have := ih (i + 1) j M' (by omega) (densityAfter_succ i ▸ sparse') (forms.trans forms')
      omega
    -- A new form costs one squaring of the density. If there has been none, start again.
    have more := (formsAfter_succ_le forms).trans forms'
    cases i with
    | succ i =>
      have := ih i (j + 1) M' (by omega) (sparse'.mono (densityAfter_succ_le i)) more
      omega
    | zero =>
      obtain ⟨M'', _, depth', sparse'', forms''⟩ := M'.first_round V ℓ (by omega)
      have := ih 0 (j + 1) M'' (by omega) sparse'' (more.trans forms'')
      omega

variable (M V ℓ) in
include V ℓ in
/-- **A coloring that hides a vector space is not deep.** -/
theorem depth_le_of_hides : M.depth ≤ 10 * rounds Ω := by
  have ten := ten_le_rounds (Ω := Ω)
  by_contra! deep
  obtain ⟨M', _, depth, sparse, -⟩ := M.first_round V ℓ (by omega)
  have := depth_le_of_progress (3 * rounds Ω) 0 0 M' (by omega) sparse (Nat.zero_le _)
  omega

end PolynomialFactoring.Coloring
