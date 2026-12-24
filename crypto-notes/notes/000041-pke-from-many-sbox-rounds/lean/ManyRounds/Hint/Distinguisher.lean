import ManyRounds.Hint.Distinguisher.Circuits

/-! # Whoever finds the secret breaks the cipher

The secret tells us which plaintexts are alive in the last round but one and have zeros in the special columns there.
They all enter the same S-box of the last round with the same input, so their ciphertexts agree in that word. We run the
circuit that finds the secret once for each guess, and check these predictions on pools that it has not seen. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical Receiver

set_option synthInstance.maxSize 1024

variable {D u R : ℕ} {C : Design D u}

namespace Receiver

/-- The request for zeros in the special columns. -/
def verification (C : Design D u) : Request C := ⟨univ.filter fun c => Special c, 0⟩

theorem verification_valid : (verification C).Valid := ⟨card_special_le.trans (by decide), Allowed.zero⟩

theorem verification_word {kept : ℕ → Finset (Word C.K)} {key : C.Key (R + 1)} {p : State D C.K} {ν : Fin D}
    (special : Special ν) (h : p ∈ candidates kept key R (verification C)) : key.encrypt p (fun _ => ν) = 0 := by
  have input : key.state (R + 1) p (fun _ => ν) = 0 := funext fun s =>
    (C.round_congr (x' := 0) fun γ column =>
      (mem_candidates.1 h).2 γ (mem_filter.2 ⟨mem_univ _, by rwa [column]⟩)).trans (by rw [C.round_zero]; rfl)
  rw [Design.Key.encrypt, substitute, input, SBox.map_zero]

theorem word_is_rare (pos : 0 < u) (β : Cell D) (w : Word C.K) : (unif (State D C.K)).pr (fun y => y β = w) ≤ 1 / 2 := by
  rw [pr_eq_of_unif (law_apply (K := fun _ : Cell D => Word C.K) β), C.card_word]
  exact one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast le_trans (by decide : 2 ≤ 4) (Nat.le_self_pow (Nat.ne_of_gt pos) 4))

theorem three_circuits_le (B Z a b c : ℕ) [IsBase B] (le : max a b + 2 ≤ c) :
    B ^ a + (Z + B ^ b) + 1 ≤ (Z + 1) * B ^ c := by
  have := (IsBase.add_le (B := B) (IsBase.add_le (e := a) (e' := b) le_rfl le_rfl) (IsBase.one_le (e := 0))).trans
    (IsBase.pow_le (e' := c) (by omega))
  have := Nat.le_mul_of_pos_right Z (IsBase.one_le (B := B) (e := c))
  rw [Nat.succ_mul Z]
  omega

end Receiver

/-- If the cipher is secure, then no circuit computes the final data from the initial ones. -/
theorem secret_is_hard_to_find {R : ℕ} (D : ℕ) (stage : 0 < R) : ∃ c, ∀ u, Large R D u → ∀ (C : Design D u) (Z : ℕ),
    PairsLookUniform (C.cipher (R + 1)) ((4 ^ u) ^ (5 * D * (R + 1))) ((Z + 1) * (4 ^ u) ^ c) →
    ∀ (L : Lists C R) (P : ∀ j : Fin R, L.Placement j) (A : (L.Fact → F2) → L.Fact → F2), HasCirc A Z →
      (unif L.Outcome).pr (fun ω => Lists.Good P ω ∧ A ((Lists.dialogue P).data 0 ω) = (Lists.dialogue P).data R ω) ≤
        1 / 2 := by
  refine ⟨2 * (R + gap R D) * ((120 + 10 * R) + (10 * R + 1 + 30)), fun u large C Z secure L P A size => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, R = j + 1 := ⟨R - 1, by omega⟩
  -- For each guess, we start the dialogue, run A, and list the candidates for verification.
  choose start start_size starts using exists_start P
  obtain ⟨list, list_size, lists⟩ := (Observer.Writes.table fun p =>
    (decides_alive P large (Nat.le_succ j) p ((verification C).MetBy j)).writes).computes
  have enough := three_circuits_le (sizeBase (j + 1) D u) Z (1 + (110 + 10 * j)) 40 (120 + 10 * (j + 1)) (by omega)
  have unused := unused_pools_look_uniform L large (secure.mono le_rfl
    ((Nat.mul_le_mul_right (sizeBase (j + 1) D u ^ (10 * (j + 1) + 1 + 30)) enough).trans (by
      rw [Nat.mul_assoc (Z + 1), ← Nat.pow_add]
      exact Nat.mul_le_mul_left _ (sizeBase_pow_le large.u_pos _))))
  let ν : Fin D := ⟨0, by have := large.wide; omega⟩
  have fails := predictions_fail (B := sizeBase (j + 1) D u) (κ := Guesses L) (data := given L) (data' := fun x => x)
    (E := fun ω p => ω.1.key.encrypt p + ω.2) unused (fun g => list_size.comp (size.comp (start_size g)))
    (fun g => word_is_rare large.u_pos (fun _ => ν) (g.2 fun _ => ν)) (few_guesses L large)
  -- If A finds the secret, then the right guess makes a right prediction.
  refine (pr_unif_fst (Ξ := State D C.K) _).symm.le.trans (le_trans (Law.pr_mono _ fun ω ⟨good, finds⟩ =>
    ⟨(fun i => L.guess ω.1.key i, ω.2), ?_⟩) fails)
  have listed (p : State D C.K) : list (A (start (fun i => L.guess ω.1.key i, ω.2) (given L ω))) p = 1 ↔
      p ∈ candidates L.kept ω.1.key j (verification C) := by
    rw [starts _ ω rfl, show list (A (Lists.view P 0 0 ω.1)) = _ from (congrArg list finds).trans (lists ω.1 good),
      bitOf_eq_one, mem_candidates]
  refine ⟨fun p member => ?_, ?_⟩
  · show ω.1.key.encrypt p (fun _ => ν) + _ = _
    rw [verification_word (ν := ν) (Nat.zero_lt_succ 2) ((listed p).1 member), zero_add]
  · exact ((Nat.mul_le_mul_right _ (twenty_seeds_le large)).trans
      (good.plentiful j (Nat.lt_succ_self j) _ verification_valid)).trans
      (Nat.mul_le_mul_left _ (card_le_card fun p member => mem_filter.2 ⟨mem_univ _, (listed p).2 member⟩))

end ManyRounds
