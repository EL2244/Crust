import OneWayHelp.Remarks.Statements
import OneWayHelp.Separation.FullyBlackBox

/-!
# Time bounds that depend on the oracle

There are only countably many pairs of a machine and a bound, so one implementation serves against all of them.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Shared Filter

/-- One implementation stays secure beside a solver for any one of countably many puzzles. -/
theorem exists_harmless_solvers {I : Type} [Countable I] (P : I → Puzzle) :
    ∃ Z, helper.Implements Z ∧ ∀ i d, ∃ E : ∀ ℓ, (P i).Y ℓ → (P i).K ℓ,
      (∀ᶠ ℓ : ℕ in atTop, Solves (1 / (ℓ : ℝ) ^ d) ((P i).draw Z ℓ) (E ℓ)) ∧ helper.SecureRelativeTo (Z, E) Z := by
  choose b budget using fun i : I × ℕ => (P i.1).exists_budget i.2
  obtain ⟨rank, injective⟩ := exists_injective_nat (I × ℕ)
  let s (j : (I × ℕ) × ℕ) : ℕ := (rank j.1).pair (b j.1 j.2)
  have le (j : (I × ℕ) × ℕ) : b j.1 j.2 ≤ s j := Nat.right_le_pair ..
  have few (n : ℕ) : ∃ F : Finset ((I × ℕ) × ℕ), F.card ≤ n ∧ ∀ j, s j = n → j ∈ F := by
    have once : Set.InjOn Prod.snd {j | s j = n} := fun j hj j' hj' same =>
      Prod.ext (injective (Nat.pair_eq_pair.1 (hj.trans hj'.symm)).1) same
    have below : Set.MapsTo Prod.snd {j | s j = n} (Finset.range n) := fun j hj =>
      Finset.mem_coe.2 (Finset.mem_range.2 (((budget j.1).large j.2).trans_le ((le j).trans_eq hj)))
    have finite := (Finset.finite_toSet _).of_injOn below once
    exact ⟨finite.toFinset, (Finset.card_le_card_of_injOn Prod.snd (by simpa using below) (by simpa using once)).trans_eq
      (Finset.card_range n), fun _ => finite.mem_toFinset.2⟩
  let E (i : I × ℕ) (t : Answers s) (ℓ : ℕ) : (P i.1).Y ℓ → (P i.1).K ℓ :=
    throughCodes ((P i.1).blank ℓ) fun y => t ⟨(i, ℓ), y⟩
  have cheap (i : I × ℕ) : Cheap (fun p : Σ j, Str (s j) => s p.1) fun Z t => (E i t, Z.toHelper) :=
    have poly := polyBounded_of_pbound (budget i).time.pbound
    cheap_pair (b := fun ℓ => (rank i + b i ℓ + 1) ^ 2) (by fun_prop)
      (fun _ _ h => Nat.pow_le_pow_left (by have := (budget i).monotone h; omega) 2) fun ℓ (y : (P i.1).Y ℓ) =>
        ⟨⟨(i, ℓ), padCode _ y⟩, unpadCode ((P i.1).blank ℓ),
          (Nat.pair_lt_max_add_one_sq (rank i) (b i ℓ)).le.trans (Nat.pow_le_pow_left (by omega) 2), fun _ => rfl⟩
  obtain ⟨Z, t, accurate, solved, secure⟩ := exists_world_for_all (fun j Z => (P j.1.1).padded Z j.2 (s j))
    (fun j => ((budget j.1).size j.2 _).mono (le j)) few _ fun i => (cheap i).swap
  exact ⟨Z.toHelper, fun κ => (accurate κ).hasTables, fun i d => ⟨E (i, d) t, (eventually_gt_atTop 0).mono
    fun ℓ pos => (budget (i, d)).solves pos (le ((i, d), ℓ)) (solved ((i, d), ℓ)), secure (i, d)⟩⟩

theorem separationHoldsForAnyTimeBound : SeparationHoldsForAnyTimeBound := fun s => by
  constructor
  · intro reduction
    have := countable_blackBox (Ω := ∀ κ, Helper κ) (Ω' := ∀ ℓ, Str ℓ → Str ℓ)
      (ask_injective_family fun _ => Function.injective_id)
    obtain ⟨Z, valid, solvers⟩ := exists_harmless_solvers
      fun C : {C : (∀ κ, Helper κ) → ∀ ℓ, Str ℓ → Str ℓ // BlackBox C} => Puzzle.inversion C.2
    obtain ⟨C, efficient, -, proof⟩ := reduction Z valid
    obtain ⟨E, solves, secure⟩ := solvers ⟨C, efficient⟩ 1
    obtain ⟨S, hS, d', broken⟩ := proof 1 E <| s.violated_of_eventually <|
      (eventually_inverts.and solves).mono fun _ h => h.1 h.2
    exact secure S hS d' broken
  · intro ε range reduction
    have := countable_blackBox (Ω := ∀ κ, Helper κ) (Ω' := ℕ → Exchange)
      (ask_injective_family fun _ => ask_injective_exchange)
    obtain ⟨Z, valid, solvers⟩ := exists_harmless_solvers
      fun C : {C : (∀ κ, Helper κ) → ℕ → Exchange // BlackBox C} => Puzzle.eavesdropping C.2
    obtain ⟨C, efficient, agree, proof⟩ := reduction Z valid
    obtain ⟨d, guessed⟩ := range.eventually_guessed
    obtain ⟨E, solves, secure⟩ := solvers ⟨C, efficient⟩ d
    obtain ⟨S, hS, d', broken⟩ := proof d E <| s.violated_of_eventually <|
      (guessed.and solves).mono fun ℓ h => h.1 (agree ℓ) h.2
    exact secure S hS d' broken

end OneWayHelp
