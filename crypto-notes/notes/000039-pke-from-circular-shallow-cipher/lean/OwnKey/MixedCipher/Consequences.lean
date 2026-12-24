import OwnKey.Background.Depth
import OwnKey.Background.Tables
import OwnKey.MixedCipher.Amplification
import Shared.Cryptography.Pseudorandom.Basic
import Shared.Probability.Triangular

/-! # Two consequences of pseudorandom ciphertexts

The low bit of the cipher is a shallow pseudorandom function, and its key is hard to find. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Function

variable {n d S T Z : ℕ} {P : Str n → Str n}

/-! ## The low bit -/

/-- The least significant bit of a sum involves no carry, so this bit of the cipher is hardly deeper than that of P. -/
theorem hasDepth_low_bit {pos : 0 < n} (shallow : HasDepth (fun x => P x ⟨0, pos⟩) d) (key : Str n × Str n) :
    HasDepth (fun x => mixedCipher P key x ⟨0, pos⟩) (1 + d + 1) :=
  have inner : HasDepth (fun x => P (x + key.1) ⟨0, pos⟩) (1 + d) :=
    shallow.comp fun j => .gate (· + ·) (.input j) (.const (key.1 j))
  (inner.gate (· + ·) (.const (key.2 ⟨0, pos⟩))).congr fun _ => addMod_low ..

/-- A circuit of size S reads at most 2S + 1 entries of a truth table. So every bit of the cipher is a pseudorandom
function. -/
theorem CiphertextsLookRandom.bit (random : CiphertextsLookRandom P Z) (small : 2 * S + 1 ≤ Z) (j : Fin n) :
    Pseudorandom (law fun key x => mixedCipher P key x j) S (1 / Z) := by
  refine indist_of_entries fun read few => ?_
  have entries := (random read Subtype.val Subtype.val_injective (by simpa using few.trans small)).map_proj
    (f := fun y x => y x j) (by fun_prop) (law_pi_unif fun _ => law_apply j)
  rw [unif_map, law_restrict Subtype.val_injective]
  exact Indist.mono entries (by omega) le_rfl

/-! ## Key recovery -/

/-- A candidate for the key can be tested on one further plaintext. If the ciphertexts are uniform, it passes with
probability 2^-n. -/
theorem CiphertextsLookRandom.key_rarely_found (random : CiphertextsLookRandom P Z) (size : HasCirc P T)
    (fits : S + T + 8 * n < Z) {attack : (Fin S → Str n × Str n) → Str n × Str n} (attack_size : HasCirc attack S)
    {x : Fin (S + 1) → Str n} (distinct : Injective x) :
    ((unif _).pr fun key => attack (fun i => (x i.succ, mixedCipher P key (x i.succ))) = key) ≤ 1 / 2 ^ n + 1 / Z := by
  let predict (y : Fin (S + 1) → Str n) := mixedCipher P (attack fun i => (x i.succ, y i.succ)) (x 0)
  have pairs : IsProj fun (y : Fin (S + 1) → Str n) (i : Fin S) => (x i.succ, y i.succ) := by fun_prop
  have predict_size : HasCirc predict _ := ((hasCirc_mixedCipher size).comp
    ((attack_size.comp_proj pairs).prodMk (IsProj.const (x 0)).wiring)).congr fun _ => rfl
  have test := (IsProj.apply 0).wiring.eqTest predict_size
  calc _ ≤ (law fun key i => mixedCipher P key (x i)).pr fun y => y 0 = predict y :=
        Law.pr_mono (unif _) fun key found => congrArg (mixedCipher P · (x 0)) (Eq.symm found)
    _ ≤ ((unif _).pr fun y => y 0 = predict y) + 1 / Z :=
        pr_le_of_test (random _ x distinct (by simp; omega)) (test.mono (by simp; omega))
    _ ≤ 1 / 2 ^ n + 1 / Z := add_le_add ((isPart_update 0).pr_le fun y => by simp [predict, pr_block_eq]) le_rfl

/-- Random plaintexts are nearly always distinct, so key recovery is hard. -/
theorem CiphertextsLookRandom.keyRecoveryIsHard (random : CiphertextsLookRandom P Z) (size : HasCirc P S)
    (pos : 0 < S) (fits : 2 * S + 8 * n < Z) (below_birthday : ((S + 1) ^ 2 + 1) * (2 * S) ≤ 2 ^ n) :
    KeyRecoveryIsHard P S := by
  intro attack attack_size
  have collide : ((unif (Fin (S + 1) → Str n)).pr fun x => ¬Injective x) ≤ (S + 1) ^ 2 / 2 ^ n := by
    simpa using pr_not_injective (ι := Fin (S + 1)) (α := Str n)
  have rare : ((S + 1) ^ 2 + 1) / 2 ^ n ≤ (1 / (2 * S) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast below_birthday
  have fooled : 1 / Z ≤ (1 / (2 * S) : ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast by omega)
  calc _ = (unif (Fin (S + 1) → Str n)).ex fun x =>
        (unif _).pr fun key => attack (fun i => (x i.succ, mixedCipher P key (x i.succ))) = key := by
        simp only [examples, ← law_comp (law_restrict (Fin.succ_injective S))]
        exact Law.ex_comm _ (unif _) _
    _ ≤ 1 / 2 ^ n + 1 / Z + (unif _).pr fun x : Fin (S + 1) → Str n => ¬Injective x :=
        Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun x distinct =>
          random.key_rarely_found size (by omega) attack_size (not_not.1 distinct)
    _ ≤ 1 / S := by linear_combination collide + rare + fooled

end OwnKey
