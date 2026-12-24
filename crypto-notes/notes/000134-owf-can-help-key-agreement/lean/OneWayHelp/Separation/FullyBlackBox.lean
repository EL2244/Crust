import OneWayHelp.Separation.Puzzles
import OneWayHelp.Statements

/-!
# The helper alone gives nothing by a fully black-box reduction

Theorem 5.1(b), proved in Section 13.2. The adversary is a table that solves the construction's puzzle at every length.
The reduction may query it, but that does not help against the helper.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Filter

/-- For every puzzle there is an implementation that stays secure beside a function that solves the puzzle. -/
theorem Puzzle.exists_harmless_solver (P : Puzzle) (d : ℕ) : ∃ (Z : ∀ κ, Helper κ) (E : ∀ ℓ, P.Y ℓ → P.K ℓ),
    helper.Implements Z ∧ (∀ᶠ ℓ : ℕ in atTop, Solves (1 / (ℓ : ℝ) ^ d) (P.draw Z ℓ) (E ℓ)) ∧
      helper.SecureRelativeTo (Z, E) Z := by
  obtain ⟨b, budget⟩ := P.exists_budget d
  let E (t : Answers b) (ℓ : ℕ) : P.Y ℓ → P.K ℓ := throughCodes (P.blank ℓ) fun y => t ⟨ℓ, y⟩
  have few (n : ℕ) : ∃ F : Finset ℕ, F.card ≤ n ∧ ∀ ℓ, b ℓ = n → ℓ ∈ F :=
    ⟨.range n, (Finset.card_range n).le, fun ℓ h => Finset.mem_range.2 (h ▸ budget.large ℓ)⟩
  have cheap : Cheap (fun p : Σ ℓ, Str (b ℓ) => b p.1) fun Z t => (E t, Z.toHelper) :=
    cheap_pair (polyBounded_of_pbound budget.time.pbound) budget.monotone fun ℓ (y : P.Y ℓ) =>
      ⟨⟨ℓ, padCode _ y⟩, unpadCode (P.blank ℓ), le_rfl, fun _ => rfl⟩
  obtain ⟨Z, t, accurate, solved, secure⟩ :=
    exists_world (fun ℓ Z => P.padded Z ℓ (b ℓ)) (fun ℓ => budget.size ℓ _) few _ cheap.swap
  exact ⟨Z.toHelper, E t, fun κ => (accurate κ).hasTables,
    (eventually_gt_atTop 0).mono fun ℓ pos => budget.solves pos le_rfl (solved ℓ), secure⟩

/-- Success at all large lengths violates either kind of security. -/
theorem Security.violated_of_eventually (s : Security) {success : ℕ → ℝ} {d : ℕ}
    (h : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ d ≤ success n) : s.Violated success d := by
  cases s
  exacts [h.frequently, h]

/-- **Theorem 5.1(b).** -/
theorem noFullyBlackBoxReduction : NoFullyBlackBoxReduction := fun s => by
  constructor
  · rintro ⟨C, ⟨efficient, -⟩, proof⟩
    obtain ⟨S, hS, reduces⟩ := proof 1
    obtain ⟨Z, E, valid, solves, secure⟩ := (Puzzle.inversion efficient).exists_harmless_solver 1
    obtain ⟨d', broken⟩ := reduces Z E valid <| s.violated_of_eventually <|
      (eventually_inverts.and solves).mono fun _ h => h.1 h.2
    exact secure S hS d' broken
  · rintro ε range ⟨C, ⟨efficient, agree⟩, proof⟩
    obtain ⟨d, guessed⟩ := range.eventually_guessed
    obtain ⟨S, hS, reduces⟩ := proof d
    obtain ⟨Z, E, valid, solves, secure⟩ := (Puzzle.eavesdropping efficient).exists_harmless_solver d
    obtain ⟨d', broken⟩ := reduces Z E valid <| s.violated_of_eventually <|
      (guessed.and solves).mono fun ℓ h => h.1 (agree Z valid ℓ) h.2
    exact secure S hS d' broken

end OneWayHelp
