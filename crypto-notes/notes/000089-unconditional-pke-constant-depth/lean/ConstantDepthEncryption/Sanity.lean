import ConstantDepthEncryption.Limits.Attacks
import ConstantDepthEncryption.Limits.TwoPrimes
import ConstantDepthEncryption.Sanity.NotGates

/-!
# Tests of the definitions of Parts I and II

A theorem that says "no circuit has an advantage" is worth only as much as the circuits can do. So we check that Eve reads the
ciphertext, counts, and uses a key that she has found. We also check that Theorem 1.1 is as strong as it ought to be: it gives
back the lower bound of Razborov and Smolensky, and it implies the printed theorem word for word.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Filter

variable {PK SK CT : Type} [Bits PK] {B : GateSet} {k s s' d d' : ℕ} {ε : ℝ}

/-! ## Bad schemes are insecure -/

/-- A bit that is sent in the clear can be read with no gates at all. -/
theorem inTheClear_insecure (small : ε < 1) : ¬Secure inTheClear B s d ε := fun secure =>
  small.not_ge (secure.one_le (eve := Prod.snd) .wiring (by simp [inTheClear]))

/-- A bit that is sent as the parity of a string, as in Section 1, can be read with a single gate of AC⁰[2]. -/
theorem parity_insecure {E : Encryption PK SK Bool (Fin k → Bool)} (correct : E.Correct 0)
    (parity : ∀ sk c, E.dec sk c = some (parityOf c)) (small : ε < 1) : ¬Secure E (.andOrMod 2) 1 1 ε := fun secure => by
  have gate : HasCircuit (.andOrMod 2) (parityOf : (Fin k → Bool) → Bool) 1 1 := by
    refine hasCircuit_bool_iff.2 ⟨_, (inSizeDepth_dvd 2 (fun _ => true) true).rename fun i : Fin k => ⟨i, ()⟩, fun c => ?_⟩
    have read (i : Fin k) : toBits c (Sigma.mk i ()) = c i := toBits_bool (c i) ()
    simp [read, parityOf, Nat.odd_iff, ← decide_not]
  refine small.not_ge (secure.one_le (gate.comp_wiring Prod.snd) fun b keys generated c encrypted => ?_)
  simpa [parity] using correct_zero_iff.1 correct b keys generated c encrypted

/-- A circuit that computes the secret key can go on to decrypt, as Alice does. -/
theorem KeyRecovered.insecure [Bits SK] [AllStrings SK] [Bits CT] {E : Encryption PK SK Bool CT} (broken : KeyRecovered E s d)
    (alice : InAC0 (Function.uncurry E.dec) s' d') (correct : E.Correct 0) (small : ε < 1) :
    ¬Secure E .andOr (s + s') (d + d') ε := fun secure => by
  obtain ⟨recover, circuit, recovers⟩ := broken.exists_function
  have withKey : HasCircuit .andOr (fun view : PK × CT => (recover view.1, view.2)) s d :=
    (circuit.comp_wiring Prod.fst).prodMk (.wiring (s := 0))
  have answer : HasCircuit .andOr (fun result : Option Bool => result.getD false) 0 0 :=
    .wiring fun _ => .inl ⟨.inr (), funext fun result => by cases result <;> rfl⟩
  refine small.not_ge (secure.one_le (answer.comp (alice.hasCircuit.comp withKey)) fun b keys generated c encrypted => ?_)
  simp [recovers keys generated, correct_zero_iff.1 correct b keys generated c encrypted]

/-- So the family that resists every constant depth is read without fail in depth `log log n + 9`, by `2 n + 1` gates. -/
theorem secure_and_insecure : ∃ (pk sk ct : ℕ → ℕ) (E : Family pk sk ct), IsConstantDepthEncryption E ∧
    ∀ᶠ n : ℕ in atTop, ∀ ε < 1, ¬Secure (E n) .andOr (2 * n + 1) (n.log2.log2 + 9) ε := by
  obtain ⟨pk, sk, ct, E, properties, broken⟩ := attacks
  refine ⟨pk, sk, ct, E, properties, broken.mono fun n ⟨climbed, _⟩ ε small => ?_⟩
  rw [two_mul, add_assoc]
  exact climbed.insecure (properties.shallow n).dec (properties.correct n) small

/-! ## Theorem 1.1 is as strong as it ought to be -/

/-- Theorem 1.1 and the barrier of Section 4 fit together, and give back the theorem of Razborov and Smolensky. In particular, the
hypotheses of the barrier can be met. -/
theorem NP_not_subset_AC0Mod {p : ℕ} (prime : p.Prime) : ¬NP ⊆ AC0Mod p := by
  obtain ⟨pk, sk, ct, E, shallow, correct, secure⟩ := encryption_in_constant_depth
  refine security_needs_lower_bound p pk sk ct E ⟨1, 9, by simpa using shallow⟩ correct fun c d => ?_
  have size : ∀ᶠ n : ℕ in atTop, n ^ c ≤ (2 : ℝ) ^ (Real.logb 2 n ^ 2) := by growth
  have advantage : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-Real.logb 2 n) ≤ 1 / 2 := by growth
  filter_upwards [secure p d 2 prime, size, advantage] with n secure size advantage
  exact secure.mono (Nat.le_floor (by exact_mod_cast size)) le_rfl advantage

/-- **Theorem 1.1 as printed**, with negations and constants counted as the paper counts them. -/
theorem encryption_as_printed : ∃ (pk sk ct : ℕ → ℕ) (E : Family pk sk ct), AsPrinted.Properties E :=
  let ⟨pk, sk, ct, E, properties⟩ := encryption_in_constant_depth
  ⟨pk, sk, ct, E, AsPrinted.properties properties⟩

end ConstantDepthEncryption
