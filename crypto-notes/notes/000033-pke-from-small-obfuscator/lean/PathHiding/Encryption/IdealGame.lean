import PathHiding.Encryption.Correctness
import Shared.Cryptography.Ideal.Basic
import Shared.Cryptography.Pseudorandom.LazyCircuits

/-!
# The chosen-ciphertext game with a uniform ciphertext and session key

Before the challenge, the attacker does not guess the ciphertext `y` of the encapsulation. After it, she does not guess the
authenticator of the other bit. So none of her queries that begin with `y` is answered, and the mask hides the message.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

/-- A random change of the oracle that rarely touches any given query rarely changes the output. -/
theorem pr_output_changes {Ω Q R X Y : Type} [Bits Q] [Bits R] [Bits X] [Bits Y] [Faithful Q] [Nonempty Q] [Faithful Y]
    [Nonempty Y] {A : (Q → R) → X → Y} {S : ℕ} {δ : ℝ} (h : HasOracleCirc A S) (x : X) (μ : Law Ω) (O' : Ω → Q → R)
    (O : Q → R) (rare : ∀ q, (μ.pr fun ω => O' ω q ≠ O q) ≤ δ) : (μ.pr fun ω => A (O' ω) x ≠ A O x) ≤ S * δ := by
  classical
  obtain ⟨T, few, run⟩ := h.exists_queryAlg id x
  calc _ ≤ μ.pr fun ω => ∃ q ∈ (T.asked O).toFinset, O' ω q ≠ O q := μ.pr_mono fun ω ne => by_contra fun none =>
        ne ((run _).symm.trans ((QueryAlg.run_congr fun q hq => by_contra fun ne =>
          none ⟨q, List.mem_toFinset.2 hq, ne⟩).trans (run O)))
    _ ≤ (T.asked O).toFinset.card * δ := μ.pr_exists_mem_le_card_mul _ fun q _ => rare q
    _ ≤ S * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (few.card_le O))
        ((μ.pr_nonneg _).trans (rare (Classical.arbitrary Q)))

open Classical in
/-- The oracle of the second stage refuses the challenge `c`. -/
def refusing {C : Type} (O : C → Option F2) (c : C) : C → Option F2 := fun c' => if c' = c then none else O c'

theorem refusing_eq {C : Type} [DecidableEq C] (O : C → Option F2) (c c' : C) :
    refusing O c c' = if c' = c then none else O c' := by
  by_cases h : c' = c <;> simp [refusing, h]

abbrev Ciphertext (N : ℕ) : Type := Blocks N × F2 × Str N

variable {N S σ : ℕ} {PK : Type}

/-- The encryption of `m`, given the outcome `t` of the encapsulation. -/
def sealBit (t : Tag N) (m : F2) : Ciphertext N := (t.1, m + t.2.1, t.2.2 (m + t.2.1))

/-- Decryption, given the decapsulation `D`. -/
def openBit (D : Blocks N → SessionKey N) (c : Ciphertext N) : Option F2 :=
  if c.2.2 = (D c.1).2 c.2.1 then some (c.2.1 + (D c.1).1) else none

/-- The decapsulation `D`, made to agree with `t`. -/
def patch (D : Blocks N → SessionKey N) (t : Tag N) : Blocks N → SessionKey N := Function.update D t.1 t.2

variable (choose : (Ciphertext N → Option F2) → PK → (F2 → F2) × Str σ)
  (guess : (Ciphertext N → Option F2) → Str σ × Ciphertext N → F2)

def secondStage (D : Blocks N → SessionKey N) (state : Str σ) (c : Ciphertext N) : F2 :=
  guess (refusing (openBit D) c) (state, c)

/-- The attacker's output in the game with the challenge bit `b`. -/
def play (D : Blocks N → SessionKey N) (pk : PK) (t : Tag N) (b : F2) : F2 :=
  secondStage guess D (choose (openBit D) pk).2 (sealBit t ((choose (openBit D) pk).1 b))

/-- The second stage with a uniform challenge that begins with `y`, when all such queries are refused. -/
def blindGuess (D : Blocks N → SessionKey N) (state : Str σ) (y : Blocks N) : Law F2 :=
  law fun p : F2 × Str N => guess (fun c => if c.1 = y then none else openBit D c) (state, y, p)

/-- The session key that seals `m` as `p.1`, and whose other authenticator is `p.2`. -/
private def keyFor (m : F2) (p : (F2 × Str N) × Str N) : SessionKey N :=
  (m + p.1.1, fun e => if e = p.1.1 then p.1.2 else p.2)

private theorem law_keyFor (m : F2) : law (keyFor (N := N) m) = unif _ := by
  refine law_bijective <| Function.bijective_iff_has_inverse.2
    ⟨fun χ => ((m + χ.1, χ.2 (m + χ.1)), χ.2 (m + χ.1 + 1)), fun p => ?_, fun χ => ?_⟩
  · simp only [keyFor, LinearBits.add_add_cancel_left, ite_true, ite_eq_right (succ_ne_self _)]
  · refine Prod.ext (LinearBits.add_add_cancel_left _ _) (funext fun e => ?_)
    by_cases h : e = m + χ.1
    exacts [(ite_eq_left h).trans (congrArg χ.2 h.symm), (ite_eq_right h).trans (congrArg χ.2 (F2.add_one_eq_of_ne h))]

variable {choose guess}

/-- The challenge shows nothing of the message, unless the attacker forges the other authenticator. -/
theorem secondStage_close (h : HasOracleCirc guess S) (D : Blocks N → SessionKey N) (state : Str σ) (y : Blocks N)
    (m : F2) : Close (S * (1 / 2 ^ N))
      (law fun χ : SessionKey N => secondStage guess (patch D (y, χ)) state (sealBit (y, χ) m))
      (blindGuess guess D state y) := by
  have sealed (p : (F2 × Str N) × Str N) : sealBit (y, keyFor m p) m = (y, p.1) := by
    simp only [sealBit, keyFor, LinearBits.add_add_cancel_left, ite_true]
  rw [← law_comp (law_keyFor m), blindGuess, ← law_fst (Ω := F2 × Str N) (Ξ := Str N), law_prod,
    law_prod (Ξ := F2 × Str N)]
  simp only [sealed, secondStage]
  refine .bind _ fun p => (close_map_map _ _ _).mono (pr_output_changes h _ _ _ _ ?_)
  rintro ⟨y', e, θ⟩
  rw [← card_strings N, ← pr_unif_eq θ]
  refine Law.pr_mono _ fun other ne => by_contra fun wrong => ne ?_
  obtain ⟨e₀, θ₀⟩ := p
  by_cases same : y' = y
  · by_cases bit : e = e₀
    · by_cases valid : θ = θ₀ <;> simp [refusing, openBit, patch, keyFor, same, bit, valid]
    · simp [refusing, openBit, patch, keyFor, same, bit, Ne.symm wrong]
  · simp [refusing, openBit, patch, same]

/-- **The ideal game is close to one that does not depend on the challenge bit.** -/
theorem play_close [Bits PK] (first : HasOracleCirc choose S) (second : HasOracleCirc guess S)
    (D : Blocks N → SessionKey N) (pk : PK) (b : F2) :
    Close (S * (1 / 2 ^ N) + S * (1 / 2 ^ N)) (law fun t : Tag N => play choose guess (patch D t) pk t b)
      ((unif (Blocks N)).bind (blindGuess guess D (choose (openBit D) pk).2)) := by
  have unguessed (c : Ciphertext N) : ((unif (Tag N)).pr fun t => openBit (patch D t) c ≠ openBit D c) ≤ 1 / 2 ^ N := by
    have long : 2 ^ N ≤ Fintype.card (Blocks N) := by
      rw [card_eq_two_pow_len]
      exact Nat.pow_le_pow_right two_pos
        (by simpa using (Nat.le_mul_self N).trans (Nat.mul_le_mul_right N (by omega : N ≤ 3 * N)))
    calc _ ≤ (unif (Tag N)).pr fun t => t.1 = c.1 :=
          Law.pr_mono _ fun t ne => by_contra fun other =>
            ne (by simp only [openBit, patch, Function.update_of_ne (Ne.symm other)])
      _ = 1 / Fintype.card (Blocks N) := by rw [pr_unif_fst (· = c.1), pr_unif_eq]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast long)
  refine Close.trans (ν := law fun t : Tag N => secondStage guess (patch D t) (choose (openBit D) pk).2
    (sealBit t ((choose (openBit D) pk).1 b))) ((close_map_map _ _ _).mono ?_) ?_
  · refine (Law.pr_mono _ fun t ne same => ne ?_).trans (pr_output_changes first pk _ _ _ unguessed)
    rw [play, same]
  · rw [law_prod]
    exact .bind _ fun y => secondStage_close second D _ y _

end PathHiding
