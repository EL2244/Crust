import WalkingOut.Statements
import WalkingOut.Security.Cancellation
import WalkingOut.Security.Hiding

/-!
# Why the parties agree and Eve does not (Section 8)

In each run Alice holds a bit `a`. If `a = 1` she applies every move to Bob's request, and if `a = 0` she ignores it.
Bob sends masked stairs. At most once he relays one of her answers instead, which takes him one stair further down
exactly when `a = 1`. Occasionally he goes to the bottom and reads `a`, as Eve can too. The weights of his strategies
move this excess of right guesses, one level at a time, to the top, where `a` is hidden.

The proof has three steps, each in a file of the folder `Security`.

1. **A relay leaves no trace** (`NoTrace`). Given `a`, the transcript shows only the level at which the run ends.
2. **Every level but the top cancels** (`Cancellation`). Given `a` and any level but 0, Bob's guess is a fair coin,
   unless the base code has a zero column.
3. **The top level hides Alice's bit** (`Hiding`). This is the only step that uses the assumption.

Here they are put together, and the majority vote turns the result into a key.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Security

namespace Security
variable {F V : Type} [Field F] [Fintype F] {n k S : ℕ} [Fact (k < n)] {run : Law (Outcome V)}
  {seen : Omega F n k → Bool → ℕ → V}

/-- The run is the real one, and what Eve sees of it is the function `seen` of `(ω, a, ℓ)`. -/
def Shows (run : Law (Outcome V)) (seen : Omega F n k → Bool → ℕ → V) : Prop :=
  run = law fun x : Omega F n k × Choices k => ⟨seen x.1 x.2.a x.2.level, x.2.a, realGuess x⟩

variable (F n k) in
/-- Since a relay leaves no trace, the transcript is such a function. -/
theorem run_shows : Shows (onCodes F n k).run fun (ω : Omega F n k) a ℓ => idealView a ℓ ω := by
  rw [Shows, ← law_comp effective_masks_are_uniform]
  exact law_congr fun coins => Outcome.ext (transcript_of_a_real_run coins) rfl (guess_of_a_real_run coins)

variable (F n k) in
/-- So is everything that Theorem 8.6 reveals. -/
theorem revealingRun_shows : Shows (revealingRun F n k) fun (ω : Omega F n k) a ℓ =>
    (idealView a ℓ ω, fun l => ℓ = l, fun t => (ω.2.1 t).matrix, if ℓ = 0 then none else some (a, ω.2.2)) := by
  rw [Shows, ← law_comp effective_masks_are_uniform]
  refine law_congr fun coins => Outcome.ext ?_ rfl (guess_of_a_real_run coins)
  exact Prod.ext (transcript_of_a_real_run coins) (Prod.ext rfl (Prod.ext (effectiveMask_eq coins.1 coins.2) rfl))

variable (F n k) in
/-- **Lemma 8.2, the distance.** The tuples `(ω, a, ℓ, s)` of a real and an ideal run differ only if the base code has a
zero column. -/
theorem real_is_close_to_ideal : Close (zeroColumnChance F n k)
    (law fun ((ω, c) : Omega F n k × Choices k) => (ω, c.a, c.level, realGuess (ω, c)))
    (law fun ((ω, c) : Omega F n k × Choices k) => (ω, c.a, c.level, c.guess c.a)) :=
  (close_map_map _ _ _).mono <|
    calc _ ≤ (unif (Omega F n k × Choices k)).pr fun x => hasZeroColumn (baseCode x.1.1) :=
          Law.pr_mono _ fun (ω, c) differ => by_contra fun no_zero => differ (by simp [realGuess, no_zero])
      _ = zeroColumnChance F n k := (pr_unif_fst fun ω : Omega F n k => hasZeroColumn (baseCode ω.1)).trans
          (pr_unif_fst fun A => hasZeroColumn (baseCode A))

/-- **Only the top is left.** The mean of `σ ψ` in a real run is within `2δ` of its mean in an ideal run, where all
levels but 0 cancel (Lemma 8.3). -/
theorem only_the_top_is_left (ψ : Omega F n k → Bool → ℕ → ℝ) (bounded : ∀ ω a ℓ, |ψ ω a ℓ| ≤ 1) :
    |((unif (Omega F n k × Choices k)).ex fun x => signOf (realGuess x) * ψ x.1 x.2.a x.2.level) -
      (((unif _).ex fun ω => ψ ω true 0) - (unif _).ex fun ω => ψ ω false 0) / (8 * (k + 1))| ≤
      2 * zeroColumnChance F n k := by
  let signed : Omega F n k × Bool × ℕ × Bool → ℝ := fun (ω, a, ℓ, s) => signOf s * ψ ω a ℓ
  have range : ∀ x, -1 ≤ signed x ∧ signed x ≤ 1 := fun (ω, a, ℓ, s) =>
    abs_le.1 (by cases s <;> simpa [signed] using bounded ω a ℓ)
  rw [← cancellation]
  exact ((real_is_close_to_ideal F n k).abs_ex_sub_le_mul (range · |>.1) (range · |>.2)).trans_eq (by ring)

variable (F n k) in
/-- **Bob leads.** Take `ψ = 2a - 1`. In an ideal run he is right with probability `1/2 + 1 / (8 (L + 1))`. His `lead`,
the chance of being right minus that of being wrong, is then `1 / (4 (L + 1))`. -/
theorem bob_leads : 1 / (4 * (k + 1)) - 2 * zeroColumnChance F n k ≤ lead (onCodes F n k).run := by
  have near := only_the_top_is_left (fun (_ : Omega F n k) a _ => signOf a) fun _ a _ => by cases a <;> simp
  have ideal : (signOf true - signOf false) / (8 * (k + 1)) = 1 / (4 * (k + 1)) := by
    field_simp
    norm_num
  rw [Law.ex_const, Law.ex_const, ideal] at near
  rw [lead, run_shows F n k]
  exact sub_le_comm.1 (abs_sub_le_iff.1 near).2

/-- **The parties agree** if at least half of the ideal lead remains. -/
theorem parties_agree (rare : zeroColumnChance F n k ≤ 1 / (16 * (k + 1))) (lam : ℕ) :
    error (walk F n k lam) ≤ Real.exp (-lam) := by
  refine majority_is_right (γ := 1 / (8 * (k + 1))) (by positivity) ?leads ?enough
  case leads =>
    calc (1 / (8 * (k + 1)) : ℝ) = 1 / (4 * (k + 1)) - 2 * (1 / (16 * (k + 1))) := by field
      _ ≤ _ := by linarith [bob_leads F n k]
  case enough =>
    calc (2 * lam : ℝ) ≤ 4 * lam := by gcongr; norm_num
      _ = numRuns k lam * (1 / (8 * (k + 1))) ^ 2 := by push_cast [numRuns]; field

variable [Bits V]

/-- **Bob's guess is hidden.** Take `ψ = f₀ - f₁`, for two circuits of Eve's. If level 0 hides `a` from each of them,
then neither is correlated with his guess. She has no oracle, which is written `noGates`. -/
theorem guess_is_hidden (shows : Shows run seen) {η : ℝ}
    (top : (law fun ω => seen ω true 0) ≈[S, η] law fun ω => seen ω false 0) :
    GuessIsHidden noGates run S (2 * zeroColumnChance F n k + 2 * η / (8 * (k + 1))) := by
  intro f₀ f₁ size₀ size₁
  have near := only_the_top_is_left (fun ω a ℓ => oneIf (f₀ (seen ω a ℓ) = 1) - oneIf (f₁ (seen ω a ℓ) = 1))
    fun _ _ _ => abs_oneIf_sub_le _ _
  have hides₀ := (abs_le.1 (top f₀ (hasCircWith_noGates.1 size₀))).2
  have hides₁ := (abs_le.1 (top f₁ (hasCircWith_noGates.1 size₁))).1
  rw [shows]
  refine (sub_le_iff_le_add.1 (abs_sub_le_iff.1 near).1).trans ?_
  gcongr
  simp only [Law.ex_sub, ex_oneIf, pr_law] at hides₀ hides₁ ⊢
  linarith

/-- **Eve does not find the key,** whatever she is shown below the top, as long as the top hides Alice's bit. -/
theorem key_is_secret (shows : Shows run seen) {ε : ℝ} (nonneg : 0 ≤ ε) (lam : ℕ)
    (top : (law fun ω => seen ω true 0) ≈[S, 4 * (k + 1) * numMoves F n * ε] law fun ω => seen ω false 0) :
    Secure (majorityVote run (numRuns k lam)) S (Statements.advantageBound F n k lam ε) := by
  refine secureWith_noGates.1 (majority_is_secret (guess_is_hidden shows top) ?_)
  calc _ = 2 * (numRuns k lam * (zeroColumnChance F n k + 1 / 2 * numMoves F n * ε)) := by field
    _ ≤ 2 * (numRuns k lam * (zeroColumnChance F n k + 4 * numMoves F n * ε)) := by gcongr; norm_num

end Security

/-- **Theorem 8.1 (security under the decision assumption).** -/
theorem security_under_decision : Statements.SecurityUnderDecision := by
  obtain ⟨c, hidden⟩ := hiding_at_level_zero
  refine ⟨c, fun F _ _ _ _ n k lam _ field _ => ⟨zero_column_is_rare F n k, (parties_agree · lam), ?_⟩⟩
  intro S ε assumption
  exact key_is_secret (run_shows F n k) assumption.nonneg lam
    ((hidden F n k S ε (by omega) assumption).map_proj IsProj.id.fst)

/-- **Theorem 8.6 (revealing the masks).** At level 0, the only extra data are the masks on the requests, and Lemma 8.4
allows for them. -/
theorem revealing_the_masks : Statements.RevealingTheMasks := by
  obtain ⟨c, hidden⟩ := hiding_at_level_zero
  refine ⟨c, fun F _ _ _ _ n k lam _ field _ S ε assumption => ?_⟩
  exact key_is_secret (revealingRun_shows F n k) assumption.nonneg lam <|
    (hidden F n k S ε (by omega) assumption).map_proj
      (f := fun x => (x.1, fun l : Fin (k + 1) => decide (0 = l.val), fun t => (x.2 t).matrix, none)) (by fun_prop)

end WalkingOut
