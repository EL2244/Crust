import SymmetricActions.Classes.Sortable

/-! # Counting the guesses

The solver is run once for each list of marks that it might have to guess. The factor `2 (n + 1)` in `guesses` makes the
reciprocal costs of all the marks add up to 1/2, so that there are at most `2 B` lists of cost `B` (Kraft's inequality). -/

noncomputable section
namespace SymmetricActions.Solver
open Finset

variable {n : ℕ}

theorem guesses_append (l l' : List (Finset (Fin n))) : guesses (l ++ l') = guesses l * guesses l' := by simp [guesses]

theorem two_le_guesses (M : Finset (Fin n)) : 2 ≤ guesses [M] := by
  have pos : 0 < n.choose #M := Nat.choose_pos (card_finset_fin_le M)
  simpa [guesses, mul_assoc] using Nat.mul_le_mul_left 2 (Nat.mul_pos n.succ_pos (Nat.pow_pos (n := 2) pos))

theorem two_pow_length_le_guesses (l : List (Finset (Fin n))) : 2 ^ l.length ≤ guesses l := by
  induction l with
  | nil => exact le_rfl
  | cons M l ih => exact (pow_succ' 2 _).trans_le ((Nat.mul_le_mul (two_le_guesses M) ih).trans (guesses_append [M] l).ge)

/-- Each set is paired with one of its own size, and the cost of guessing them all is at most `B`. -/
def CostsAtMost (guessed : List (Finset (Fin n) × Finset (Fin n))) (B : ℝ) : Prop :=
  (∀ m ∈ guessed, #m.2 = #m.1) ∧ (guesses (guessed.map Prod.fst) : ℝ) ≤ B

theorem CostsAtMost.two_pow_length_le {l : List (Finset (Fin n) × Finset (Fin n))} {B : ℝ} (h : CostsAtMost l B) :
    2 ^ l.length ≤ B :=
  le_trans (by exact_mod_cast (List.length_map Prod.fst (as := l)) ▸ two_pow_length_le_guesses (l.map Prod.fst)) h.2

/-- Kraft's inequality, by induction on a bound for the length. -/
theorem exists_cover (N : ℕ) {B : ℝ} (nonneg : 0 ≤ B) : ∃ G : Finset (List (Finset (Fin n) × Finset (Fin n))),
    (#G : ℝ) ≤ 2 * B ∧ ∀ l, l.length < N → CostsAtMost l B → l ∈ G := by
  induction N generalizing B with
  | zero => exact ⟨∅, by simpa using nonneg, by simp⟩
  | succ N ih =>
    by_cases small : B < 1
    · exact ⟨∅, by simpa using nonneg, fun l _ h =>
        absurd ((one_le_pow₀ (by norm_num)).trans h.two_pow_length_le) (not_le.2 small)⟩
    -- The lists that can follow a first mark of size `s`.
    choose G few covers using fun s : ℕ => ih (B := B / (2 * (n + 1) * (n.choose s : ℝ) ^ 2)) (by positivity)
    let starting (s : ℕ) := (((univ : Finset (Fin n)).powersetCard s ×ˢ (univ : Finset (Fin n)).powersetCard s) ×ˢ G s).image
      fun z => z.1 :: z.2
    have each (s) (hs : s ∈ range (n + 1)) : (#(starting s) : ℝ) ≤ B / (n + 1) := by
      have pos : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.1 hs))
      calc (#(starting s) : ℝ) ≤ n.choose s * n.choose s * #(G s) := by
            exact_mod_cast card_image_le.trans (by simp [card_product, card_powersetCard])
        _ ≤ n.choose s * n.choose s * (2 * (B / (2 * (n + 1) * (n.choose s : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left (few s) (by positivity)
        _ = B / (n + 1) := by field_simp
    refine ⟨insert [] ((range (n + 1)).biUnion starting), ?_, ?_⟩
    · calc (#(insert [] ((range (n + 1)).biUnion starting)) : ℝ) ≤ ∑ s ∈ range (n + 1), (#(starting s) : ℝ) + 1 := by
            exact_mod_cast (card_insert_le _ _).trans (Nat.succ_le_succ card_biUnion_le)
        _ ≤ ∑ _ ∈ range (n + 1), B / (n + 1) + 1 := by linarith [sum_le_sum each]
        _ = B + 1 := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp
        _ ≤ 2 * B := by linarith
    · rintro (_ | ⟨m, l⟩) short ⟨sizes, cost⟩
      · exact mem_insert_self _ _
      have le : #m.1 ≤ n := card_finset_fin_le _
      have pos : (0 : ℝ) < n.choose #m.1 := by exact_mod_cast Nat.choose_pos le
      have rest : l ∈ G #m.1 := covers _ l (Nat.lt_of_succ_lt_succ short) ⟨fun m' h => sizes m' (.tail _ h), by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact_mod_cast cost⟩
      refine mem_insert_of_mem (mem_biUnion.2 ⟨#m.1, mem_range.2 (Nat.lt_succ_of_le le), mem_image.2 ⟨(m, l), ?_, rfl⟩⟩)
      simp [mem_product, mem_powersetCard, sizes m (.head _), rest]

/-- There are at most `2 ^ (b + 1)` lists of cost `2 ^ b`, and they are short. -/
theorem exists_guess_lists {b : ℝ} (le : b ≤ n) : ∃ G : Finset (List (Finset (Fin n) × Finset (Fin n))),
    (#G : ℝ) ≤ 2 * 2 ^ b ∧ (∀ l ∈ G, l.length ≤ n) ∧ ∀ l, CostsAtMost l (2 ^ b) → l ∈ G := by
  obtain ⟨G, few, covers⟩ := exists_cover (n := n) (n + 1) (B := 2 ^ b) (by positivity)
  refine ⟨{l ∈ G | l.length ≤ n}, le_trans (by exact_mod_cast card_filter_le _ _) few, fun l hl => (mem_filter.1 hl).2,
    fun l cost => ?_⟩
  have short : l.length ≤ n := by
    have := cost.two_pow_length_le
    rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff (by norm_num)] at this
    exact_mod_cast this.trans le
  exact mem_filter.2 ⟨covers l (Nat.lt_succ_of_le short) cost, short⟩

end SymmetricActions.Solver
