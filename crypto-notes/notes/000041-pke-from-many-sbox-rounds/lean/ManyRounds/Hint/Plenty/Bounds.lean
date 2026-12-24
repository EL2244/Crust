import ManyRounds.Hint.Estimates
import ManyRounds.Hint.Plaintexts
import ManyRounds.Hint.Plenty.Covering

/-! # The union bound and the covering lemma, with our parameters -/

noncomputable section
namespace ManyRounds.Plenty
open Pke Finset Function Classical

variable {D u R : ℕ}

/-- How popular an S-box input may be in round i. -/
def popularity (R D u i : ℕ) : ℝ := (seedLength R D u : ℝ) ^ (2 * i + 2) / 2 ^ u

theorem popularity_mono {i j : ℕ} (le : i ≤ j) : popularity R D u i ≤ popularity R D u j :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast seedLength_pos R D u) (by omega)) (by positivity)

theorem seedLength_pow_le {k : ℕ} (hk : k ≤ 100) : seedLength R D u ^ k ≤ 2 ^ u :=
  (Nat.pow_le_pow_left (seedLength_le_repeats 0) k).trans (repeats_pow_le 0 (by have := @gap_ge R D; omega))

theorem four_pow (u : ℕ) : 4 ^ u = (2 ^ u) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; rfl

variable (large : Large R D u)
include large

/-- The order of the constants. -/
theorem ordered : D ≤ D ^ 2 ∧ D ^ 2 ≤ (R + 1) * D ^ 2 ∧ 100 * ((R + 1) * D ^ 2 + 1) = gap R D ∧
    gap R D ≤ seedLength R D u ∧ seedLength R D u ≤ 2 ^ u ∧ 300 * (R + 1) ≤ D :=
  ⟨Nat.le_self_pow (by decide) D, Nat.le_mul_of_pos_left _ (Nat.succ_pos R), rfl, large.gap_le,
    (pow_one _).ge.trans (seedLength_pow_le (by decide)), large.wide⟩

theorem le_popularity (i : ℕ) : 4 / 2 ^ u ≤ popularity R D u i := by
  have : 4 ≤ seedLength R D u ^ (2 * i + 2) :=
    le_trans (by have := ordered large; omega) (Nat.le_self_pow (by omega) _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)

/-- Polynomially many events of probability 2^-λ. -/
theorem union_bound {n : ℕ} (few : n ≤ (2 ^ u) ^ (10 * D ^ 2)) :
    n * (1 / 2 : ℝ) ^ seedLength R D u ≤ 1 / (seedLength R D u : ℝ) ^ 3 := by
  have : n * seedLength R D u ^ 3 ≤ 2 ^ seedLength R D u := by
    refine (Nat.mul_le_mul few (seedLength_pow_le (by decide))).trans ?_
    rw [← pow_succ, ← pow_mul, mul_comm u]
    exact Nat.pow_le_pow_right two_pos (le_trans (Nat.mul_le_mul_right u (by have := ordered large; omega))
      ((Nat.le_self_pow (by decide) _).trans large.logarithms))
  have pos := seedLength_pos R D u
  rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast this

theorem card_requests_le (C : Design D u) : Fintype.card (Finset (Fin D) × State D C.K) ≤ (2 ^ u) ^ (3 * D ^ 2) := by
  have := ordered large
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, C.card_state, four_pow, ← pow_mul (2 ^ u),
    show 3 * D ^ 2 = D ^ 2 + 2 * D ^ 2 by omega, pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right two_pos this.1).trans (Nat.pow_le_pow_left (by omega) _))

/-- A list that fits into stage j covers a fraction λ/t^gap of each of polynomially many spread sets. -/
theorem exists_short_list (C : Design D u) (j : ℕ) {ι J Coin α : Type} [Fintype ι] [Fintype J] [Finite Coin]
    [Nonempty Coin] (sets : Fintype.card ι ≤ (2 ^ u) ^ (3 * D ^ 2)) (cells : Fintype.card J ≤ (R + 1) * D ^ 2)
    {g : C.Key R → J → Coin → Word C.K} (uniform : ∀ key β, law (g key β) = unif _) (X : C.Key R → ι → Finset α)
    (x : C.Key R → J → α → Word C.K) :
    ∃ F : Finset Coin, (R + 1) * #F + 2 * 2 ^ u ≤ listLength R D u j ∧
      (unif (C.Key R)).pr (fun key => ¬∀ i, (∀ β, Spread (popularity R D u R) (X key i) (x key β)) →
        ∀ covered : Finset α, (∀ a ∈ X key i, (∀ β, ∃ c ∈ F, g key β c = x key β a) → a ∈ covered) →
          seedLength R D u * #(X key i) ≤ repeats R D u j ^ gap R D * #covered) ≤ 1 / (seedLength R D u : ℝ) ^ 3 := by
  have order := ordered large
  have seed := seedLength_le_repeats (R := R) (D := D) (u := u) j
  have small := @repeats_pow_le R D u j
  rw [listLength]
  generalize repeats R D u j = t at *
  have pos : 0 < t := by omega
  obtain ⟨n, above, below⟩ : ∃ n, 4 ^ u ≤ n * t ^ 35 ∧ n * t ^ 35 ≤ 2 * 4 ^ u := by
    refine ⟨4 ^ u / t ^ 35 + 1, (Nat.lt_mul_div_succ _ (Nat.pow_pos pos)).le.trans_eq (mul_comm _ _), ?_⟩
    rw [Nat.succ_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) ((small (by omega)).trans (Nat.pow_le_pow_left (by decide) u))
  have long : Fintype.card (Word C.K) + n ≤ n * t ^ 36 := by
    rw [C.card_word, pow_succ, ← mul_assoc]
    exact (Nat.add_le_add above (Nat.le_mul_of_pos_right n (Nat.pow_pos pos))).trans
      ((mul_two _).ge.trans (Nat.mul_le_mul_left _ (by omega)))
  have thin : 8 * Fintype.card J * seedLength R D u ^ (2 * R + 2) * ((t ^ 36) ^ Fintype.card J) ^ 2 ≤ 2 ^ u := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show _ ≤ t by omega) (Nat.pow_le_pow_left seed _))).trans ?_
    rw [← pow_succ', ← pow_mul, ← pow_mul, ← pow_add]
    exact small (by omega)
  have share : seedLength R D u * (2 * (t ^ 36) ^ Fintype.card J) ≤ t ^ gap R D := by
    refine (Nat.mul_le_mul seed (Nat.mul_le_mul_right _ (show 2 ≤ t by omega))).trans ?_
    rw [← pow_mul, ← pow_succ', ← pow_succ']
    exact Nat.pow_le_pow_right pos (by omega)
  generalize t ^ 36 = T at *
  obtain ⟨F, short, covers⟩ := exists_covering_list uniform X x (seedLength R D u) (δ := popularity R D u R)
    (le_trans (by positivity) (le_popularity large R)) long (by
      rw [popularity, ← mul_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_one (by positivity)]
      exact_mod_cast thin)
  refine ⟨F, ?_, le_trans (Law.pr_mono _ fun key h => ?_)
    (covers.trans (union_bound large (sets.trans (Nat.pow_le_pow_right (by omega) (by omega)))))⟩
  · have size : (R + 1) * #F ≤ t * (t * (t * n)) :=
      Nat.mul_le_mul (by omega) (short.trans (Nat.mul_le_mul seed (Nat.mul_le_mul_right n (by omega))))
    refine (Nat.le_div_iff_mul_le (Nat.pow_pos pos)).2 (Nat.le_of_mul_le_mul_right (c := t ^ 2) ?_ (Nat.pow_pos pos))
    calc _ ≤ (t * (t * (t * n)) + 2 * 2 ^ u) * t ^ 30 * t ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right size _))
      _ = n * t ^ 35 + 2 * 2 ^ u * t ^ 32 := by ring
      _ ≤ 2 * 4 ^ u + 2 * 2 ^ u * 2 ^ u := Nat.add_le_add below (Nat.mul_le_mul_left _ (small (by omega)))
      _ = 4 ^ u * 2 ^ 2 := by rw [four_pow]; generalize 2 ^ u = h; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  · by_contra none
    refine h fun i spread covered all => ?_
    have enough := not_lt.1 fun few => none ⟨i, spread, few⟩
    refine (Nat.mul_le_mul_left _ enough).trans ?_
    rw [← mul_assoc]
    refine Nat.mul_le_mul share (card_le_card fun a ha => ?_)
    simp only [mem_filter] at ha
    exact all a ha.1 ha.2

end ManyRounds.Plenty
