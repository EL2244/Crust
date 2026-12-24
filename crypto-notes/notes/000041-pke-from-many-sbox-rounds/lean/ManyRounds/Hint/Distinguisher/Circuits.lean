import ManyRounds.Hint.Distinguisher.Pairs
import ManyRounds.Hint.Distinguisher.Prediction
import ManyRounds.Hint.Receiver.Answers

/-! # From known pairs to the initial data, and from the secret to a set of plaintexts -/

noncomputable section
namespace ManyRounds.Receiver
open Pke Finset Function Classical Lists Observer Observer.Decides

set_option synthInstance.maxSize 1024

variable {D u R : ℕ} {C : Design D u} (L : Lists C R)

/-- All that the reduction guesses: a guess for each stage, and the constant that is added to the ciphertexts. -/
abbrev Guesses : Type := (∀ j : Fin R, L.Guess j) × State D C.K

instance small_guesses : IsSmall (sizeBase R D u) (∀ j : Fin R, L.Guess j) (10 * R) :=
  IsSmall.pi fun j => IsSmall.of_injective (injective_id (α := L.Guess j))

theorem few_guesses (large : Large R D u) : 20 * Fintype.card (Guesses L) ≤ 2 ^ seedLength R D u := by
  have wide := large.wide
  have pos := large.u_pos
  have rounds : 100 * (R + 1) ≤ gap R D :=
    Nat.mul_le_mul_left 100 ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < D by omega))).trans (Nat.le_succ _))
  refine (Nat.mul_le_mul (by decide : 20 ≤ 2 ^ 5)
    ((IsSmall.card_le (sizeBase R D u) (Guesses L)).trans (sizeBase_pow_le pos _))).trans ?_
  rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
  refine Nat.pow_le_pow_right (by decide) (le_trans ?_ large.logarithms)
  have factor : 1 ≤ (R + gap R D) * u := Nat.mul_pos (by omega) pos
  calc _ = 5 + (R + gap R D) * u * (40 * R + 4) := by ring
    _ ≤ (R + gap R D) * u * (40 * R + 4 + 5) := by rw [Nat.mul_add _ _ 5]; omega
    _ ≤ 2 * gap R D * u * (40 * R + 4 + 5) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = gap R D * u * (80 * R + 18) := by ring
    _ ≤ _ := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_mul_of_pos_right _ pos))

variable {L}

variable (P : ∀ j : Fin R, L.Placement j)

/-- With the right guess, the reduction computes the initial data of the dialogue. -/
theorem exists_start (g : Guesses L) : ∃ start : Hashes L × Dealt L (State D C.K × State D C.K) → L.Fact → F2,
    HasCirc start (sizeBase R D u ^ 40) ∧
      ∀ ω, g = (fun j : Fin R => L.guess ω.1.key j, ω.2) → start (given L ω) = view P 0 0 ω.1 := by
  let O : Observer (sizeBase R D u) (L.Outcome × State D C.K) _ :=
    ⟨fun ω => g = (fun j : Fin R => L.guess ω.1.key j, ω.2), given L⟩
  suffices notes : ∀ j note, O.Decides 2 fun ω => OnRecord P 0 0 ω.1 j note from
    ((Writes.table fun f : L.Fact => (notes f.1 f.2).writes).mono (c' := 40)).computes
  intro j note
  cases note with
  | guess g' => exact (Decides.const O (g.1 j = g')).of_iff fun ω right => by rw [show g = _ from right]; rfl
  | hash m y => exact (seen (O := O) (fun x => x.1 j m y) fun ω => (bitOf_bit_eq_one (ω.1.hash j m y)).symm).mono
  | answer | shown | difference =>
    exact (Decides.const O False).of_iff fun _ _ => ⟨False.elim, fun h => Nat.not_lt_zero _ h.1⟩
  | member σ k p y =>
    refine (provided (Allowed p) fun _ => decides_seen_value (O := O) (fun x => x.2 j σ k) (p, y + g.2)).of_iff
      fun ω right => ?_
    rw [show g = _ from right]
    constructor
    · rintro ⟨allowed, pair⟩
      obtain ⟨rfl, ciphertext⟩ := Prod.mk.inj pair
      exact ⟨Nat.zero_le _, ⟨allowed, fun _ h => absurd h (Nat.not_lt_zero _)⟩, rfl, add_right_cancel ciphertext⟩
    · rintro ⟨-, alive, rfl, rfl⟩
      exact ⟨alive.1, rfl⟩

/-- Whoever has the secret can follow the retained plaintexts through the rounds. -/
theorem decides_alive (large : Large R D u) {i : ℕ} (le : i ≤ R) (p : State D C.K) (φ : State D C.K → Prop) :
    (party P (view P R R)).Decides (110 + 10 * i) fun ω => Alive L.kept ω.key i p ∧ φ (ω.key.state i p) := by
  induction i generalizing φ with
  | zero =>
    exact (Decides.const _ (Allowed p ∧ φ p)).of_iff fun _ _ =>
      ⟨fun h => ⟨⟨h.1, fun _ h => absurd h (Nat.not_lt_zero _)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  | succ i ih =>
    refine (any fun x => provided (Allowed x ∧ Retained L.kept i x) fun h => (ih (Nat.le_of_succ_le le) (· = x)).and
      ((hasAnswers_view large P le).round h.1 (fun β => kept_asked (h.2 β).1) φ)).of_iff fun ω _ => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨-, retained⟩, ⟨alive, rfl⟩, holds⟩
      exact ⟨alive_succ.2 ⟨alive, retained⟩, holds⟩
    · rintro ⟨alive, holds⟩
      obtain ⟨alive, retained⟩ := alive_succ.1 alive
      exact ⟨_, ⟨alive.allowed, retained⟩, ⟨alive, rfl⟩, holds⟩

end ManyRounds.Receiver
