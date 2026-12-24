import GroupDiameter.Doubling

/-! # Reaching a third of the points (Section 7.1)

We apply the doubling theorem over and over. Each doubling raises `log log t` by `1 / (43 log n)`, so there are at most
`43 log n log log n` of them. -/

open Equiv Real

namespace GroupDiameter

variable {n t : ℕ}

/-- Suppose that a product of at least `a` factors with property `P` always has property `Q`. Then a product of at least
`b a` such factors can be cut into `b` consecutive blocks with property `Q`. -/
theorem exists_blocks {M : Type*} [Monoid M] {P Q : M → Prop} {a b : ℕ}
    (block : ∀ l : List M, (∀ x ∈ l, P x) → a ≤ l.length → Q l.prod) (hb : 1 ≤ b) {L : List M} (hL : ∀ x ∈ L, P x)
    (long : b * a ≤ L.length) : ∃ B : List M, B.length = b ∧ (∀ y ∈ B, Q y) ∧ B.prod = L.prod := by
  induction b, hb using Nat.le_induction generalizing L with
  | base => exact ⟨[L.prod], rfl, by simpa using block L hL (by omega), by simp⟩
  | succ b _ ih =>
    rw [Nat.succ_mul] at long
    obtain ⟨B, rfl, hB, prod⟩ := ih (L := L.drop a) (fun x hx => hL x (List.mem_of_mem_drop hx)) (by simp; omega)
    have first := block (L.take a) (fun x hx => hL x (List.mem_of_mem_take hx)) (by simp; omega)
    exact ⟨(L.take a).prod :: B, rfl, List.forall_mem_cons.2 ⟨first, hB⟩, by simp [prod]⟩

/-- A walk that is past the threshold mixes a third of the points after `q ≤ 43 log n (log log n - log log t)`
doublings. -/
theorem exists_doublings {t : ℕ} (h : PastThreshold n t) : ∃ q : ℕ, q / (43 * log n) ≤ log (log n) - log (log t) ∧
    ∀ μs : List (Law (Perm (Fin n))), (∀ μ ∈ μs, Mixes μ t) → 2 ^ q ≤ μs.length → Mixes μs.prod (n / 3) := by
  by_cases third : 3 * t ≤ n
  · have more := h.lt_afterDoubling
    have room := h.afterDoubling_small
    obtain ⟨q, few, rest⟩ := exists_doublings (t := afterDoubling n t) (h.mono more.le (by omega))
    refine ⟨q + 1, by rw [Nat.cast_succ, add_div]; linarith [h.log_log_afterDoubling], fun μs mixes long => ?_⟩
    have pair : ∀ l : List (Law (Perm (Fin n))), (∀ μ ∈ l, Mixes μ t) → 2 ≤ l.length → Mixes l.prod (afterDoubling n t)
      | μ₁ :: μ₂ :: l, hl, _ => by
        rw [List.prod_cons, List.prod_cons, ← mul_assoc]
        exact ((hl μ₁ (by simp)).doubling (hl μ₂ (by simp)) h third).mul_right _
    obtain ⟨pairs, length, doubled, prod⟩ :=
      exists_blocks (Q := (Mixes · (afterDoubling n t))) pair q.one_le_two_pow mixes long
    exact prod ▸ rest pairs doubled length.ge
  · refine ⟨0, by simpa using log_le_log (zero_lt_one.trans_le h.one_le_log_t) h.log_le, ?_⟩
    exact fun | μ :: l, mixes, _ => ((mixes μ (by simp)).mul_right l.prod).mono (by omega)
termination_by n - t

/-- **Lemma 7.1.** -/
theorem third_of_the_points : ThirdOfThePoints := by
  intro n t μs h mixes long
  obtain ⟨q, few, enough⟩ := exists_doublings h
  have log_t_pos := zero_lt_one.trans_le h.one_le_log_t
  have : (2 : ℝ) ^ q ≤ (log n / log t) ^ (30 * log n) := by
    rw [div_le_iff₀ (by linarith [h.log_n_pos])] at few
    rw [← rpow_natCast, rpow_def_of_pos two_pos, rpow_def_of_pos (div_pos h.log_n_pos log_t_pos), exp_le_exp,
      log_div h.log_n_pos.ne' log_t_pos.ne']
    linarith [mul_le_mul_of_nonneg_right (by linarith [log_two_lt_d9] : log 2 ≤ 30 / 43) q.cast_nonneg]
  exact enough μs mixes (by exact_mod_cast this.trans long)

end GroupDiameter
