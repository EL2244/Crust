import ArbitraryGates.Definitions
import ArbitraryGates.Bets.Sparsification
import Shared.Complexity.Circuit.Bool
import Superlinear.SignedSums

/-! # Bet on the CNF (Section 7.3)

If a function is a threshold of a few CNFs, one of them predicts it with some advantage. That CNF may have too many
clauses, so we bet also on a case of the sparsification lemma. What remains is a circuit of linear size. The width of
the clauses affects only its size, and not its advantage. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset ProofSystems Superlinear
variable {α : Type} {f : α → F2} {k m : ℕ}

/-- A CNF takes two gates for each literal and one for each clause. -/
theorem hasCirc_cnf [Bits α] {ψ : CNF (Idx α)} (width : ψ.WidthAtMost k) :
    HasCirc (fun x : α => ψ.Holds (truthValues x)) (ψ.length * (k * 2 + 1)) := by
  have literal (l : Literal (Idx α)) : HasCirc (fun x : α => truthValues x l.1 == l.2) 1 :=
    HasCirc.boolOp (· == ·) (Circ.bit (j := l.1) Circ.id).toBool (Circ.const l.2)
  refine Circ.of_iff (Circ.eq_true (HasCirc.all ψ fun C hC =>
    (HasCirc.any C fun l _ => literal l).mono (Nat.mul_le_mul_right 2 (width C hC)))) fun x => ?_
  simp only [CNF.Holds, Clause.Holds, List.all_eq_true, List.any_eq_true, beq_iff_eq]

variable [Finite α] [Nonempty α]

/-- How much the bet that `P` holds says about `f`. -/
def advantageOn (f : α → F2) (P : α → Prop) : ℝ := (unif α).ex fun x => bitSign (f x) * 𝟙[P x]

/-- The advantage is half the difference between the correlations of two predictors: the constant 0, and `P` itself. -/
theorem abs_advantageOn_le {P : α → Prop} [DecidablePred P] {γ : ℝ}
    (constant : correlation (fun _ => 0) f ≤ γ) (test : correlation (fun x => if P x then 1 else 0) f ≤ γ) :
    |advantageOn f P| ≤ γ := by
  have difference : 2 * advantageOn f P =
      (unif α).ex (fun x => bitSign (0 + f x)) - (unif α).ex fun x => bitSign ((if P x then 1 else 0) + f x) := by
    rw [advantageOn, ← Law.ex_const_mul, ← Law.ex_sub]
    exact Law.ex_congr _ fun x => by split_ifs with holds <;> simp [holds, bitSign_add, two_mul]
  rw [correlation, abs_le] at constant test
  exact abs_le.2 ⟨by linarith [constant.1, test.2], by linarith [constant.2, test.1]⟩

variable [Bits α]

/-- **The discriminator lemma** of Hajnal, Maass, Pudlák, Szegedy and Turán: not all CNFs have a small advantage. -/
theorem IsThresholdOfCNFs.discriminator (h : IsThresholdOfCNFs f k m) {γ : ℝ}
    (small : ∀ ψ : CNF (Idx α), ψ.WidthAtMost k → |advantageOn f fun x => ψ.Holds (truthValues x)| ≤ γ) :
    1 ≤ (4 * m + 1) * γ := by
  classical
  obtain ⟨r, ψ, weight, θ, width, total, threshold⟩ := h
  let vote (x : α) : ℤ := ∑ i, if (ψ i).Holds (truthValues x) then weight i else 0
  have bounded (x : α) : |vote x| ≤ m :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => by split_ifs <;> simp).trans total)
  -- Twice the threshold may be taken odd and at most `2 * m + 1`. Then the vote always misses it, on the right side.
  obtain ⟨c, short, margin⟩ : ∃ c : ℤ, |c| ≤ 2 * m + 1 ∧
      ∀ x, if f x = 1 then 1 ≤ 2 * vote x - c else 1 ≤ c - 2 * vote x := by
    refine ⟨2 * max (-(m : ℤ)) (min θ (m + 1)) - 1, abs_le.2 (by omega), fun x => ?_⟩
    have := abs_le.1 (bounded x)
    simp only [show f x = 1 ↔ θ ≤ vote x from threshold x]
    split_ifs <;> omega
  have always : |advantageOn f fun _ => True| ≤ γ := by simpa [CNF.Holds] using small [] nofun
  have scaled {a b : ℝ} (le : |b| ≤ γ) : a * b ≤ |a| * γ :=
    (le_abs_self _).trans ((abs_mul a b).trans_le (mul_le_mul_of_nonneg_left le (abs_nonneg a)))
  calc 1 ≤ (unif α).ex fun x => bitSign (f x) * (c - 2 * vote x) := Law.const_le_ex _ fun x => by
        have := margin x
        rcases F2.eq_zero_or_one (f x) with value | value <;> rw [value] at this ⊢
        · rw [bitSign_zero, one_mul]; exact_mod_cast (ite_eq_right zero_ne_one).mp this
        · rw [bitSign_one, neg_one_mul, neg_sub]; exact_mod_cast (ite_eq_left rfl).mp this
    _ = c * advantageOn f (fun _ => True) +
          2 * ∑ i, -weight i * advantageOn f fun x => (ψ i).Holds (truthValues x) := by
        simp only [advantageOn, ← Law.ex_const_mul, ← Law.ex_sum, ← Law.ex_add]
        refine Law.ex_congr _ fun x => ?_
        have : ∑ i, -weight i * (bitSign (f x) * 𝟙[(ψ i).Holds (truthValues x)]) = -bitSign (f x) * vote x := by
          rw [Int.cast_sum, mul_sum]
          exact sum_congr rfl fun i _ => by split_ifs with holds <;> simp [holds, mul_comm]
        rw [this, ind_true]
        ring
    _ ≤ |(c : ℝ)| * γ + 2 * ((∑ i, |(weight i : ℝ)|) * γ) := by
        rw [sum_mul]
        exact add_le_add (scaled always) (mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ => (scaled (small _ (width i))).trans_eq (by rw [abs_neg])) zero_le_two)
    _ ≤ (2 * m + 1) * γ + 2 * (m * γ) := by
        have nonneg : 0 ≤ γ := (abs_nonneg _).trans always
        gcongr
        · exact_mod_cast short
        · exact_mod_cast total
    _ = (4 * m + 1) * γ := by ring

/-- **Proposition 7.4 and the proof of Theorem 5.2.** A threshold of `k`-CNFs of total weight `m` is predicted by a
circuit of linear size, with a correlation of at least 2^(-ηn) / (4m + 1). -/
theorem bet_on_cnf : ∃ C ≥ (1 : ℝ), ∀ {α : Type} [Bits α] [Finite α] [Nonempty α] {f : α → F2} {k m : ℕ} {η : ℝ},
    2 ≤ k → 0 < η → η < 1 → IsThresholdOfCNFs f k m → ∃ (guess : α → F2) (s : ℕ), HasCirc guess s ∧
      s ≤ (C * k / η) ^ (4 * k) * len α ∧ 1 ≤ (4 * m + 1) * (2 : ℝ) ^ (η * len α) * correlation guess f := by
  refine ⟨16, by norm_num, fun {α} _ _ _ f k m η wide pos small threshold => ?_⟩
  classical
  have two : (2 : ℝ) ≤ k := by exact_mod_cast wide
  have large : 16 * k ≤ 16 * k / η := le_div_self (by positivity) pos small.le
  -- Take the best of all circuits of this size.
  obtain ⟨guess, ⟨s, circuit, size⟩, best⟩ := Set.exists_max_image
    {g : α → F2 | ∃ s : ℕ, HasCirc g s ∧ s ≤ (16 * k / η) ^ (4 * k) * len α} (correlation · f) (Set.toFinite _)
    ⟨fun _ => 0, 0, Circ.const 0, by rw [Nat.cast_zero]; positivity⟩
  have sparse {ψ : CNF (Idx α)} (width : ψ.WidthAtMost k) (few : ψ.length ≤ (16 * k / η) ^ (3 * k) * len α) :
      |advantageOn f fun x => ψ.Holds (truthValues x)| ≤ correlation guess f := by
    refine abs_advantageOn_le (best _ ⟨s, (Circ.const 0).mono s.zero_le, size⟩)
      (best (fun x => if ψ.Holds (truthValues x) then 1 else 0) ⟨_, Circ.indicator (hasCirc_cnf width), ?_⟩)
    have clause : (k : ℝ) * 2 + 1 ≤ (16 * k / η) ^ k := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
    push_cast
    exact (mul_le_mul few clause (by positivity) (by positivity)).trans_eq
      (by rw [mul_right_comm, ← pow_add, ← Nat.succ_mul])
  -- Any CNF is a sum of few sparse ones.
  refine ⟨guess, s, circuit, size, (threshold.discriminator fun ψ width => ?_).trans_eq (mul_assoc _ _ _).symm⟩
  obtain ⟨ι, _, case, few, cases, splits⟩ := sparsification (by omega) pos small.le width
  rw [card_idx] at few cases
  calc _ = |∑ i, advantageOn f fun x => (case i).Holds (truthValues x)| := by
        simp only [advantageOn, splits, mul_sum, Law.ex_sum]
    _ ≤ ∑ _i : ι, correlation guess f :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => sparse (cases i).1 (cases i).2)
    _ ≤ _ := by rw [sum_const, card_univ, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right few (abs_nonneg _)

end ArbitraryGates
