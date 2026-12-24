import FeistelBeyondBirthday.Contracting.States

/-! # A test splits into pieces (Lemma 9.5, Step 1)

A test on `t` ciphertexts is a sum of `(n + 1) ^ t` pieces. For each ciphertext, a piece has a last word that it looks at, and it
averages to zero over that word. We split off one word at a time. The pieces are orthogonal, so a bound for every piece gives a bound
for the test at the price of their number, which is a little better than the paper's constant. -/

noncomputable section
namespace FeistelBeyondBirthday.Contracting
open Equiv Finset Function

variable {G : Type} [AddCommGroup G] {n t : ℕ}

/-- The tuple that is `g` in word `i` of block `a`, and zero elsewhere. -/
def oneWord (a : Fin t) (i : Fin (n + 1)) (g : G) : Fin t → Block G n := Pi.single a (Pi.single i g)

/-- `φ` does not look at word `i` of block `a`. -/
def Ignores (a : Fin t) (i : Fin (n + 1)) (φ : (Fin t → Block G n) → ℝ) : Prop := ∀ g, Periodic φ (oneWord a i g)

theorem apply_add_single {φ : (Fin t → Block G n) → ℝ} {a : Fin t} {y : Block G n} (h : ∀ i, y i = 0 ∨ Ignores a i φ)
    (X : Fin t → Block G n) : φ (X + Pi.single a y) = φ X := by
  rw [← univ_sum_single y]
  induction (univ : Finset (Fin (n + 1))) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, add_comm (Pi.single i _), Pi.single_add, ← add_assoc, ← ih]
    rcases h i with h | h
    · simp [h]
    · exact h _ _

variable [Fintype G]

/-- `φ` averages to zero under a random shift drawn from `ν`. -/
def Cancels (ν : Law (Fin t → Block G n)) (φ : (Fin t → Block G n) → ℝ) : Prop := ∀ X, (ν.ex fun Y => φ (X + Y)) = 0

/-- In block `a`, the function `φ` averages to zero over word `i` and ignores the later words. -/
def EndsAt (a : Fin t) (i : Fin (n + 1)) (φ : (Fin t → Block G n) → ℝ) : Prop :=
  Cancels (law (oneWord a i)) φ ∧ ∀ j, i < j → Ignores a j φ

/-- The mean of `φ` over word `i` of block `a`. -/
def wordMean (a : Fin t) (i : Fin (n + 1)) (φ : (Fin t → Block G n) → ℝ) (X : Fin t → Block G n) : ℝ :=
  (unif G).ex fun g => φ (X + oneWord a i g)

variable {φ ψ : (Fin t → Block G n) → ℝ} {a a' : Fin t} {i i' : Fin (n + 1)} {ν : Law (Fin t → Block G n)}

omit [Fintype G] in
theorem Ignores.sub (h : Ignores a i φ) (h' : Ignores a i ψ) : Ignores a i (φ - ψ) := fun g => (h g).sub (h' g)

omit [Fintype G] in
theorem Cancels.sub (h : Cancels ν φ) (h' : Cancels ν ψ) : Cancels ν (φ - ψ) := fun X => by simp [Law.ex_sub, h X, h' X]

theorem Ignores.wordMean (h : Ignores a i φ) : Ignores a i (wordMean a' i' φ) := fun g X =>
  Law.ex_congr _ fun _ => by rw [add_right_comm, h]

theorem Cancels.wordMean (h : Cancels ν φ) : Cancels ν (wordMean a i φ) := fun X =>
  (ν.ex_comm (unif G) fun Y g => φ (X + Y + oneWord a i g)).trans <|
    (Law.ex_congr _ fun g => (ν.ex_congr fun Y => congrArg φ (add_right_comm X Y (oneWord a i g))).trans (h _)).trans
      (Law.ex_const _ 0)

theorem ignores_wordMean : Ignores a i (wordMean a i φ) := fun g X => by
  simpa [wordMean, oneWord, Pi.single_add, add_assoc] using ex_unif_comp (law_add_left g) fun g => φ (X + oneWord a i g)

theorem cancels_sub_wordMean : Cancels (law (oneWord a i)) (φ - wordMean a i φ) := fun X => by
  simp only [ex_law, Pi.sub_apply, ignores_wordMean _ X, Law.ex_sub, Law.ex_const]
  exact sub_self _

/-- A function that ignores a word is orthogonal to one that averages to zero over it. -/
theorem Ignores.orthogonal (h : Ignores a i φ) (h' : Cancels (law (oneWord a i)) ψ) : ∑ X, φ X * ψ X = 0 :=
  calc ∑ X, φ X * ψ X = (unif G).ex fun g => ∑ X, φ (X + oneWord a i g) * ψ (X + oneWord a i g) :=
        ((Law.ex_congr _ fun g => Equiv.sum_comp (Equiv.addRight (oneWord a i g)) fun X => φ X * ψ X).trans (Law.ex_const ..)).symm
    _ = 0 := (Law.ex_sum ..).trans (sum_eq_zero fun X _ => by
      simp only [h _ X, Law.ex_const_mul]
      exact mul_eq_zero_of_right _ (h' X))

/-- The operator `K` multiplies the squared norm of `φ` by at most `c`. -/
def Shrinks {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (K : (Ω → ℝ) →+ (Ω' → ℝ)) (c : ℝ) (φ : Ω → ℝ) : Prop :=
  ∑ X, K φ X ^ 2 ≤ c * ∑ X, φ X ^ 2

variable {Ω' : Type} [Fintype Ω'] {K : ((Fin t → Block G n) → ℝ) →+ (Ω' → ℝ)} {c c' : ℝ}

omit [AddCommGroup G] in
theorem Shrinks.add (h : Shrinks K c φ) (h' : Shrinks K c' ψ) (hc : 0 ≤ c) (hc' : 0 ≤ c') (orthogonal : ∑ X, φ X * ψ X = 0) :
    Shrinks K (c + c') (φ + ψ) := by
  have cross : 2 * ∑ X, K φ X * K ψ X ≤ c * ∑ X, ψ X ^ 2 + c' * ∑ X, φ X ^ 2 := by
    refine two_mul_le_add_of_sq_le_mul (by positivity) (by positivity) ?_
    linarith [sum_mul_sq_le_sq_mul_sq univ (K φ) (K ψ), mul_le_mul h h' (by positivity) (by positivity)]
  simp only [Shrinks, map_add, Pi.add_apply, add_sq, sum_add_distrib, mul_assoc, ← mul_sum, orthogonal] at h h' ⊢
  linarith

/-- Split one block into its words, from the last to the first. `P` says what is known of the other blocks. -/
theorem shrinks_of_endsAt (hc : 0 ≤ c) (P : ((Fin t → Block G n) → ℝ) → Prop)
    (stable : ∀ i φ, P φ → P (wordMean a i φ) ∧ P (φ - wordMean a i φ)) (piece : ∀ i φ, P φ → EndsAt a i φ → Shrinks K c φ)
    (hP : P φ) (centred : Cancels (law (Pi.single a)) φ) {k : ℕ} (hk : k ≤ n + 1) (ignores : ∀ j : Fin (n + 1), k ≤ j → Ignores a j φ) :
    Shrinks K (k * c) φ := by
  induction k generalizing φ with
  | zero =>
    obtain rfl : φ = 0 := funext fun X => by
      simpa [apply_add_single fun j => .inr (ignores j (Nat.zero_le _))] using centred X
    simp [Shrinks]
  | succ k ih =>
    let i : Fin (n + 1) := ⟨k, hk⟩
    have early := ih (stable i φ hP).1 centred.wordMean (by omega) fun j hj => by
      rcases hj.eq_or_lt with eq | lt
      · exact (Fin.ext eq : i = j) ▸ ignores_wordMean
      · exact (ignores j lt).wordMean
    have last := piece i _ (stable i φ hP).2 ⟨cancels_sub_wordMean, fun j hj => (ignores j hj).sub (ignores j hj).wordMean⟩
    simpa [add_mul] using early.add last (by positivity) hc (ignores_wordMean.orthogonal cancels_sub_wordMean)

/-- **It is enough to bound the pieces of a test.** -/
theorem shrinks_of_pieces (hc : 0 ≤ c) (piece : ∀ (i : Fin t → Fin (n + 1)) φ, (∀ a, EndsAt a (i a) φ) → Shrinks K c φ)
    (test : IsTest φ) : Shrinks K ((n + 1) ^ t * c) φ := by
  suffices ∀ (S : Finset (Fin t)) φ, (∀ a ∈ S, Cancels (law (Pi.single a)) φ) → (∀ a ∉ S, ∃ i, EndsAt a i φ) →
      Shrinks K ((n + 1) ^ #S * c) φ by
    simpa using this univ φ (fun a _ X => by
      have shift (y) : X + Pi.single a y = update X a (X a + y) := funext fun a' => by by_cases h : a' = a <;> simp [h]
      simp only [ex_law, shift]
      rw [ex_unif_comp (law_add_left (X a)) fun y => φ (update X a y), ex_unif, test.sum_eq_zero, zero_div]) (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro φ _ ends
    choose i hi using fun a => ends a (notMem_empty a)
    simpa using piece i φ hi
  | insert a S ha ih =>
    intro φ centred ends
    rw [card_insert_of_notMem ha, pow_succ', mul_assoc]
    nth_rw 1 [← Nat.cast_succ]
    refine shrinks_of_endsAt (a := a) (by positivity)
      (fun φ => (∀ a ∈ S, Cancels (law (Pi.single a)) φ) ∧ ∀ a' ∉ insert a S, ∃ i, EndsAt a' i φ) (fun i φ h => ⟨?_, ?_⟩)
      (fun i φ h here => ih φ h.1 fun a' ha' => ?_) ⟨fun a' h => centred a' (mem_insert_of_mem h), ends⟩
      (centred a (mem_insert_self ..)) le_rfl fun j hj => by omega
    · exact ⟨fun a ha => (h.1 a ha).wordMean, fun a ha => (h.2 a ha).imp fun _ h => ⟨h.1.wordMean, fun j hj => (h.2 j hj).wordMean⟩⟩
    · exact ⟨fun a ha => (h.1 a ha).sub (h.1 a ha).wordMean,
        fun a ha => (h.2 a ha).imp fun _ h => ⟨h.1.sub h.1.wordMean, fun j hj => (h.2 j hj).sub (h.2 j hj).wordMean⟩⟩
    · by_cases eq : a' = a
      · exact ⟨i, eq ▸ here⟩
      · exact h.2 a' (by simp [eq, ha'])

end FeistelBeyondBirthday.Contracting
