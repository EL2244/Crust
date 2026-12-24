import CipherToDecoding.Search.Statistic
import CipherToDecoding.Search.TrueGuess
import CipherToDecoding.Search.WrongGuess

/-!
# A circuit that tests one bit of the final key

A guess passes if its statistic is estimated to be clearly positive at every depth. The test goes wrong only if an
estimate is bad, if the true guess has a low statistic, or if a wrong guess has a high statistic at every depth.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Function

variable {E : Cipher} {q S N : ℕ} [NeZero q]

/-- The plaintexts of `2 N` pairs of trials. -/
abbrev Plaintexts (E : Cipher) (q N : ℕ) : Type := Fin (2 * N) → Fin 2 → Fin (q + 1) → Block E.n

/-- A test is given its guesses, the matrices, and the known pairs on these plaintexts. -/
abbrev Test (E : Cipher) (q N : ℕ) : Type := Guesses E × (Fin (2 * N) → Fin 2 → E.Pairs (q + 1)) → F2

/-- The size of the estimate for one depth. -/
def estimateSize (N : ℕ) : ℕ := 2 * N * (2 * N + 2) ^ 2 + 2 * N * (statisticSize N + 1)

/-- The size of the test of one guess. -/
def testSize (N : ℕ) : ℕ := N * (estimateSize N + 1)

/-- What is known when the search reaches the site `σ`, as a function of the key `K`. All guesses `κ K w` are right near
`j` and below `p`, and the true one is right for some way above `p` too. -/
structure Knowledge (σ : Site E) (ι : Type) where
  /-- The final key near the position 0, which the predictor uses for redrawing. -/
  κ₀ : Block E.n → Block E.n
  /-- The last round key above `j`. -/
  c : Block E.n → Block E.n
  /-- The guesses for the final key. -/
  κ : Block E.n → ι → Block E.n
  /-- Which of them is the true one. -/
  truth : Block E.n → ι
  guessed : ∀ K, AgreeOn (c K) (E.roundKey E.last.succ K) σ.j 1 (14 * σ.ℓ + 2)
  known : ∀ K w, AgreeOn (κ K w) (E.finalKey K) σ.j (-1) (29 * σ.ℓ)
  below : ∀ K w, AgreeOn (κ K w) (E.finalKey K) σ.p (-11 * σ.ℓ) 0
  right : ∀ K, AgreeOn (κ K (truth K)) (E.finalKey K) σ.p (-11 * σ.ℓ) (3 + 2 * σ.ℓ)

variable {σ : Site E} {ι : Type}

/-- The verdict of a test on the guess `w`, for the instance and the plaintexts `x`. -/
def Knowledge.verdict (k : Knowledge σ ι) (test : Test E q N) (w : ι) (x : E.Instance × Plaintexts E q N) : F2 :=
  test (((k.κ₀ x.1.1, k.c x.1.1, k.κ x.1.1 w), E.entries x.1.2), fun a b => (view x.1 (x.2 a b)).2)

/-- The true guess passes the test, and no guess with a wrong bit at `p` does. -/
def Knowledge.Decides (k : Knowledge σ ι) (test : Test E q N) (x : E.Instance × Plaintexts E q N) : Prop :=
  k.verdict test (k.truth x.1.1) x = 1 ∧ ∀ w, k.verdict test w x = 1 → k.κ x.1.1 w σ.p = E.finalKey x.1.1 σ.p

namespace Distinguisher
variable (D : Distinguisher E q S) (𝓛 : E.Ensemble) (k : Knowledge σ ι) {ε η θ γ : ℝ}

/-- The statistic of the guess `w` at the depth `d`, on the instance `ω`. -/
def statistic (w : ι) (d : ℕ) (ω : E.Instance) : ℝ :=
  (D.target ω σ.j (k.κ₀ ω.1)).statistic σ (k.c ω.1) (k.κ ω.1 w) (ω.2 E.last) d

/-- Few instances have a correlation and yet give the true guess a low statistic. -/
theorem pr_true_guess_fails (d : ℕ) (hε : 0 < ε) (hη : 0 < η) :
    (𝓛.instances.pr fun ω =>
      ε ≤ D.correlation ω σ.j (k.κ₀ ω.1) ∧ D.statistic k (k.truth ω.1) d ω < η / 4 * σ.share) ≤
        η / ε ^ 2 + 8 * (8 * q + 13) * (1 / 2 ^ σ.ℓ) / η :=
  𝓛.pr_le_of_last_matrix fun K L => by
    simp only [statistic, correlation, D.target_update, update_self]
    exact (D.target (K, L) σ.j (k.κ₀ K)).pr_true_guess_fails σ (k.guessed K) (k.known K _) (k.right K) d hε hη

/-- Few instances give a wrong guess a high statistic at every depth. -/
theorem pr_wrong_guess_passes (w : ι) :
    (𝓛.instances.pr fun ω => k.κ ω.1 w σ.p ≠ E.finalKey ω.1 σ.p ∧
      ∀ d < 4 * σ.ℓ, 8 * (q + 1) * (1 / 2 ^ σ.ℓ) * σ.share < D.statistic k w d ω) ≤ 1 / 2 ^ (4 * σ.ℓ) :=
  𝓛.pr_le_of_last_matrix fun K L => by
    simp only [statistic, D.target_update, update_self]
    by_cases wrong : k.κ K w σ.p ≠ E.finalKey K σ.p
    · exact (Law.pr_mono _ fun _ => And.right).trans
        ((D.target (K, L) σ.j (k.κ₀ K)).pr_wrong_guess_passes σ (k.c K) (k.known K w) (k.below K w) wrong)
    · exact (Law.pr_eq_zero _ fun _ h => wrong h.1).trans_le (by positivity)

variable [Fintype ι]

/-- One circuit compares the statistic at the depth `d` with a threshold `θ`, and rarely misjudges any guess. -/
theorem exists_estimate (hn : E.n ≤ N) (hq : q ≤ N) (hS : S ≤ N) (hθ : |θ| ≤ 1) (hγ : 0 < γ) (d : ℕ) :
    ∃ test : Test E q N, HasCirc test (estimateSize N) ∧
      ((𝓛.instances.prod (unif _)).pr fun x => ∃ w, Misjudges θ γ (D.statistic k w d x.1) (k.verdict test w x)) ≤
        Fintype.card ι * (4 / (N * γ ^ 2)) := by
  have : Nonempty ι := ⟨k.truth 0⟩
  obtain ⟨test, circ, accurate⟩ := (D.isMean_statisticScore σ hn hq hS d).exists_test hθ hγ
    ((NeZero.pos q).trans_le hq) ((unif ι).prod 𝓛.instances) (unif (Fin 2 → Fin (q + 1) → Block E.n))
    (fun p => ((k.κ₀ p.2.1, k.c p.2.1, k.κ p.2.1 p.1), E.entries p.2.2)) fun p P b => (view p.2 (P b)).2
  refine ⟨test, circ, (Law.pr_exists_le _ _).trans ?_⟩
  rw [sum_eq_card_mul_ex_unif]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ accurate) (Nat.cast_nonneg _)
  rw [Law.ex_prod]
  refine Law.ex_congr _ fun w => (Law.pr_prod _ _ _).trans (Law.ex_congr _ fun ω => ?_)
  simp only [statistic, Knowledge.verdict]
  rw [unif_fun (Fin (2 * N)), D.ex_statisticScore]

/-- **The test of one bit.** On the instances where the predictor has the correlation `ε`, it rarely fails to decide.
The threshold `η` and the accuracy `γ` of the estimates are chosen in `Search/Parameters`. -/
theorem exists_bit_test (hn : E.n ≤ N) (hq : q ≤ N) (hS : S ≤ N) (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (margin : γ + 8 * (q + 1) * (1 / 2 ^ σ.ℓ) * σ.share ≤ η / 8 * σ.share) :
    ∃ test : Test E q N, HasCirc test (testSize N) ∧
      ((𝓛.instances.prod (unif _)).pr fun x => ε ≤ D.correlation x.1 σ.j (k.κ₀ x.1.1) ∧ ¬k.Decides test x) ≤
        (4 * σ.ℓ : ℕ) * (Fintype.card ι * (4 / (N * γ ^ 2)) + (η / ε ^ 2 + 8 * (8 * q + 13) * (1 / 2 ^ σ.ℓ) / η)) +
          Fintype.card ι * (1 / 2 ^ (4 * σ.ℓ)) := by
  have share := σ.share_pos
  have threshold : |η / 8 * σ.share| ≤ 1 :=
    (abs_of_pos (by positivity)).trans_le (mul_le_one₀ (by linarith) share.le σ.share_le_one)
  choose estimate circ accurate using fun d : Fin (4 * σ.ℓ) => D.exists_estimate 𝓛 k hn hq hS threshold hγ d
  have passes (w x) : k.verdict (fun z => ∏ d, estimate d z) w x = 1 ↔ ∀ d, k.verdict (estimate d) w x = 1 := by
    rw [Knowledge.verdict,
      ← F2.prod_eq_ite (c := ∀ d, k.verdict (estimate d) w x = 1) _ _ (by simp [Knowledge.verdict])]
    split_ifs with h
    exacts [iff_of_true rfl h, iff_of_false (by decide) h]
  -- the three kinds of accident
  have accidents := (Law.pr_or_le _ _ _).trans <| add_le_add
    (Law.pr_exists_le_card_mul_const _ fun d => (Law.pr_or_le _ _ _).trans <|
      add_le_add (accurate d) ((pr_ignore_plaintexts _ _).trans_le (D.pr_true_guess_fails 𝓛 k d hε hη)))
    (Law.pr_exists_le_card_mul_const _ fun w => (pr_ignore_plaintexts _ _).trans_le (D.pr_wrong_guess_passes 𝓛 k w))
  rw [Fintype.card_fin] at accidents
  refine ⟨fun z => ∏ d, estimate d z, (HasCirc.prod _ fun d _ => circ d).mono
    (Nat.mul_le_mul_right _ (by have := σ.fits; simp; omega)), le_trans (Law.pr_mono _ ?_) accidents⟩
  -- without an accident, the test decides
  rintro x ⟨correlated, undecided⟩
  by_contra fine
  simp only [not_or, not_exists] at fine
  have noise : 0 ≤ 8 * ((q : ℝ) + 1) * (1 / 2 ^ σ.ℓ) * σ.share := by positivity
  refine undecided ⟨(passes _ x).2 fun d => by_contra fun rejected => ?_, fun w passed => by_contra fun wrong => ?_⟩
  · exact (fine.1 d).1 _ (.inl ⟨by linarith [not_lt.1 (not_and.1 (fine.1 d).2 correlated)], rejected⟩)
  · exact fine.2 w ⟨wrong, fun d hd => not_le.1 fun small =>
      (fine.1 ⟨d, hd⟩).1 w (.inr ⟨by linarith, (passes w x).1 passed _⟩)⟩

end Distinguisher

end CipherToDecoding.Search
