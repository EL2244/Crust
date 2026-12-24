import RefutingSat.Dense.Locks.Repetition
import RefutingSat.Dense.Votes.Ballots
import RefutingSat.Dense.System

/-!
# Locks from walks and ballots (Sections 4.2 and 4.5, Construction 10.12 and Lemma 10.13)

A walk for `p` gives the pad `ℓ + b σ` for the guess `x p = b`. If the guess is right, the coin drops out and the pad is the
sum of `x` over the endpoints. If it is wrong, the coin hides the pad.

To lock a bit under the condition that a ballot forces `b`, we go through all partial assignments to its variables that
imply the result `b`. Each gets the sum of the pads for its guesses, and the bit is sent under all of these. If the ballot
forces `b`, one of them guesses only reliable variables, and all correctly. If it forces the other bit, each of them guesses
some reliable variable wrongly.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Finset Ballot

variable {V I L : Type} [Fintype I] [Fintype L] {t : ℕ}

/-- The pad of a walk for a guess. Making no guess gives the pad 0. -/
def Walk.pad (guess : Option F2) (w : Walk V I) : (I ⊕ I → V) × F2 := (w.1, guess.elim 0 (w.2.1 + · * w.2.2))

/-- How the holder of the assignment `z` reads it. -/
def readEnds (z : V → F2) (guess : Option F2) (ends : I ⊕ I → V) : F2 := guess.elim 0 fun _ => ∑ i, z (ends i)

/-- The pad for a family of guesses, with `2 t` walks for each. -/
def padFor (t : ℕ) (walk : V → Law (Walk V I)) (var : L → V) (guess : L → Option F2) :=
  sumOfPads fun k : L × Fin (2 * t) => (walk (var k.1)).map (Walk.pad (guess k.1))

/-- If the guesses are right, the rule gives `b`. Where no guess is made, the value may be anything. -/
def Implies (rule : (L → F2) → F2) (b : F2) (guess : L → Option F2) : Prop :=
  ∀ w, (∀ l c, guess l = some c → w l = c) → rule w = b

/-- A locked bit: for each family of guesses and each repetition, the endpoints of all walks and one padded bit. -/
abbrev Locked (V I L : Type) (t : ℕ) : Type := (L → Option F2) → Fin (32 * t) → (L × Fin (2 * t) → I ⊕ I → V) × F2

variable [DecidableEq L]

/-- Locks the bit `m` under the condition that the ballot `β` forces `b`. -/
def lock (t : ℕ) (walk : V → Law (Walk V I)) (β : Ballot V L) (b m : F2) : Law (Locked V I L t) :=
  send t (padFor t walk β.1) (Implies β.2 b) m

/-- Reads all pads with the given assignment, and takes them off. -/
def unlock (p : Locked V I L t × (V → F2)) : F2 := receive (fun guess e => ∑ k, readEnds p.2 (guess k.1) (e k)) p.1

variable [Fintype V] [Nonempty V] {Λ : ℕ} {x z : V → F2}

/-- For the right guess, an assignment near `x` reads the pad. -/
theorem Reliable.noise_le {p : V} {μ : Law (Walk V I)} (h : Reliable Λ x p μ) :
    noise (readEnds z (some (x p))) (μ.map (Walk.pad (some (x p)))) ≤
      1 / Λ + Fintype.card (I ⊕ I) * (unif V).pr fun a => z a ≠ x a := by
  refine (μ.pr_le_add (G := fun w => ∃ i, z (w.1 i) ≠ x (w.1 i)) fun w wrong => ?_).trans
    (add_le_add h.correct (μ.pr_exists_le_card_mul_const fun i => by rw [← h.uniform i]; rfl))
  refine or_iff_not_imp_right.2 fun same right => ?_
  simp only [ne_eq, not_exists, not_not] at same
  simp only [Walk.pad, readEnds, Option.elim, same, right] at wrong
  exact (by decide : ∀ e σ b : F2, e + σ * b + b * σ + e ≠ 1) _ _ _ wrong

/-- For the wrong guess, the pad contains the coin, which the endpoints hide. -/
theorem Reliable.leak_le [DecidableEq I] {p : V} {μ : Law (Walk V I)} (h : Reliable Λ x p μ) (large : 8 ≤ Λ) {b : F2}
    (ne : b ≠ x p) : leak (μ.map (Walk.pad (some b))) ≤ 1 / 2 := by
  refine Dense.leak_le fun guess bounded => ?_
  have hidden := h.hides (fun e => guess e * bitSign (∑ i, x (e i))) fun e => by
    rw [abs_mul, abs_bitSign, mul_one]; exact bounded e
  have correct := h.correct.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large : (8 : ℝ) ≤ Λ))
  rw [Law.pr_eq] at correct
  refine (μ.ex_mono (ψ := fun w => guess w.1 * bitSign (∑ i, x (w.1 i)) * bitSign w.2.2 +
    2 * if w.2.1 ≠ ∑ i, x (w.1 i) + w.2.2 * x p then 1 else 0) fun w => ?_).trans ?_
  · change guess w.1 * bitSign (w.2.1 + b * w.2.2) ≤ _
    rw [mul_assoc, ← bitSign_add]
    split_ifs with wrong
    · have small (c : F2) : |guess w.1 * bitSign c| ≤ 1 := by rw [abs_mul, abs_bitSign, mul_one]; exact bounded _
      linarith [(abs_le.1 (small (w.2.1 + b * w.2.2))).2, (abs_le.1 (small (∑ i, x (w.1 i) + w.2.2))).1]
    · rw [not_not.1 wrong, (by decide : ∀ a b e σ : F2, b ≠ a → e + σ * a + b * σ = e + σ) _ _ _ _ ne]
      simp
  · rw [Law.ex_add, Law.ex_const_mul]
    linarith

variable {walk : V → Law (Walk V I)} {β : Ballot V L} {b : F2}

/-- An assignment near `x` opens the lock for the bit that the ballot forces. -/
theorem lock_opens (forces : Forces (fun p => Reliable Λ x p (walk p)) x β b)
    (quiet : Fintype.card L * (2 * t) * (1 / Λ + Fintype.card (I ⊕ I) * (unif V).pr fun a => z a ≠ x a) ≤ 1 / 8) (m : F2) :
    ((lock t walk β b m).pr fun text => unlock (text, z) ≠ m) ≤ Fintype.card (L → Option F2) / 2 ^ t := by
  classical
  let honest (l : L) : Option F2 := if Reliable Λ x (β.1 l) (walk (β.1 l)) then some (x (β.1 l)) else none
  have opens := @receive_send (L → Option F2) _ _ t (padFor t walk β.1) (Implies β.2 b)
    (fun guess e => ∑ k : L × Fin (2 * t), readEnds z (guess k.1) (e k))
  simp only [lock, unlock]
  refine @opens (fun guess => ?_) honest (fun w h => forces w fun l good => h l _ (ite_eq_left good)) ?_ m
  · -- Each walk is taken an even number of times, so the bias is not negative.
    have bias := noise_sumOfPads (fun k : L × Fin (2 * t) => readEnds z (guess k.1))
      fun k => (walk (β.1 k.1)).map (Walk.pad (guess k.1))
    simp only [Fintype.prod_prod_type, prod_const, card_univ, Fintype.card_fin, pow_mul] at bias
    have := bias.ge.trans' (prod_nonneg fun _ _ => pow_nonneg (sq_nonneg _) t)
    rw [padFor]
    linarith
  · refine (noise_sumOfPads_le (fun k : L × Fin (2 * t) => readEnds z (honest k.1)) _).trans
      ((sum_le_card_nsmul _ _ (1 / Λ + Fintype.card (I ⊕ I) * (unif V).pr fun a => z a ≠ x a) fun k _ => ?_).trans
        (le_trans (by simp [mul_add]) quiet))
    by_cases good : Reliable Λ x (β.1 k.1) (walk (β.1 k.1)) <;> simp only [honest, good, ite_true, ite_false]
    · exact good.noise_le
    · refine (Law.pr_eq_zero (walk (β.1 k.1)) fun _ => (by decide : (0 + 0 : F2) ≠ 1)).trans_le ?_
      exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Law.pr_nonneg ..))

/-- The lock for the other bit hides its contents. -/
theorem lock_hides (forces : Forces (fun p => Reliable Λ x p (walk p)) x β b) (large : 8 ≤ Λ) {c : F2} (ne : c ≠ b)
    (m : F2) : Close (32 * Fintype.card (L → Option F2) / 2 ^ t) (lock t walk β c m) (lock t walk β c 0) := by
  classical
  refine (send_hides (ε := (1 / 2) ^ (2 * t)) (by positivity) (fun guess implies => ?_) m).mono ?_
  · obtain ⟨l, good, mistaken⟩ :
        ∃ l, Reliable Λ x (β.1 l) (walk (β.1 l)) ∧ (guess l).getD (x (β.1 l)) ≠ x (β.1 l) := by
      by_contra none
      exact ne ((implies (fun l => (guess l).getD (x (β.1 l))) fun l _ h => by simp [h]).symm.trans
        (forces _ fun l good => not_not.1 fun h => none ⟨l, good, h⟩))
    obtain ⟨a, guessed⟩ := Option.ne_none_iff_exists'.1 fun h : guess l = none => by simp [h] at mistaken
    rw [padFor, leak_sumOfPads, Fintype.prod_prod_type, ← mul_prod_erase _ _ (mem_univ l)]
    refine (mul_le_of_le_one_right (prod_nonneg fun _ _ => leak_nonneg _) (prod_le_one₀
      (fun _ _ => prod_nonneg fun _ _ => leak_nonneg _)
      fun _ _ => prod_le_one₀ (fun _ _ => leak_nonneg _) fun _ _ => leak_le_one _)).trans ?_
    simp only [prod_const, card_univ, Fintype.card_fin, guessed]
    exact pow_le_pow_left₀ (leak_nonneg _) (good.leak_le large (by simpa [guessed] using mistaken)) _
  · have : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
    calc _ ≤ Fintype.card (L → Option F2) * (32 * 2 ^ t * (1 / 2 : ℝ) ^ (2 * t)) := by gcongr
      _ = _ := by rw [one_div_pow, two_mul, pow_add]; field_simp

end RefutingSat.Dense
