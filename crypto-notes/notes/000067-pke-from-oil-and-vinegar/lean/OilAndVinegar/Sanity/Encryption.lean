import OilAndVinegar.Scheme.FairCoins
import Shared.Cryptography.OneWay.FromKeyAgreement

/-!
# Tests of the conclusion

Nothing here is used by the proofs. Our notions of correctness and sampling agree with the library's, and the conclusion
of Theorem 1.1 cannot hold for a statistical reason: it gives one-way functions. A scheme that sends the bit in the
clear fails it, and so does one that ignores the bit.
-/

noncomputable section
namespace OilAndVinegar.Sanity
open Complexity Cryptography Filter

variable {PK SK C : Type} {E : Encryption PK SK F2 C}

/-- Over the field with two elements, sampling with field coins is the library's sampling with fair coins. -/
theorem samplableOver_two {α : Type} [Coded α] {Y : α → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) :
    SamplableOver F2 μ ↔ Samplable μ := .rfl

/-- Perfect correctness is the library's correctness with error zero. -/
theorem perfectlyCorrect_iff : PerfectlyCorrect E ↔ E.CorrectForMostKeys 0 := by
  rw [Encryption.CorrectForMostKeys, (Law.pr_nonneg ..).ge_iff_eq']
  simp only [Law.pr_eq_zero_iff, not_exists, ne_eq, not_not, Encryption.error, PerfectlyCorrect]

/-- In a perfectly correct scheme, no public key and ciphertext can come from both bits. -/
theorem views_disjoint (correct : PerfectlyCorrect E) {view : PK × C} (zero : view ∈ (E.view fun _ => 0).support) :
    view ∉ (E.view fun _ => 1).support := by
  simp only [Encryption.view, Law.mem_support_bind, Law.mem_support_map] at zero ⊢
  obtain ⟨keys, possible, text, encrypts_zero, rfl⟩ := zero
  rintro ⟨keys', -, text', encrypts_one, same⟩
  rw [(Prod.mk.inj same).1, (Prod.mk.inj same).2] at encrypts_one
  exact zero_ne_one <| Option.some.inj <|
    (correct keys possible 0 text encrypts_zero).symm.trans (correct keys possible 1 text encrypts_one)

/-- So the conclusion is about size: a circuit that is large enough to hold a table of all views reads the bit. -/
theorem large_circuit_reads_bit [Bits PK] [Bits C] [Faithful PK] [Faithful C] [Fintype PK] [Fintype C]
    (correct : PerfectlyCorrect E) : ∃ size, ∀ ε, E.Hides size ε → 1 ≤ ε := by
  classical
  let lookUp (view : PK × C) : F2 := if view ∈ (E.view fun _ => 1).support then 1 else 0
  have on_one : (E.view fun _ => 1).pr (lookUp · = 1) = 1 := Law.pr_eq_one_iff.2 fun _ possible => ite_eq_left possible
  have on_zero : (E.view fun _ => 0).pr (lookUp · = 1) = 0 :=
    Law.pr_eq_zero_iff.2 fun _ possible => (ite_eq_right (views_disjoint correct possible)).trans_ne zero_ne_one
  obtain ⟨size, circuit⟩ : ∃ size, HasCirc lookUp size := ⟨_, .table lookUp⟩
  exact ⟨size, fun ε hides => by simpa only [on_one, on_zero, sub_zero, abs_one] using hides 1 0 lookUp circuit⟩

/-- **The conclusion of Theorem 1.1 gives one-way functions.** -/
theorem one_way_functions_follow {F : Type} [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F]
    (h : PseudorandomEncryptionExists F) : OneWayFunctionExists Polynomially :=
  (fair_coins_suffice F h).oneWayFunctionExists

/-! ## Two broken schemes -/

/-- An ensemble does not look random if a circuit of constant size always accepts it, but rejects half of all strings. -/
theorem not_looksRandom {X : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Finite (X n)] [∀ n, Nonempty (X n)] {μ : ∀ n, Law (X n)}
    (size : ℕ) (seen : ∀ᶠ n in atTop, ∃ D : X n → F2,
      HasCirc D size ∧ (μ n).pr (D · = 1) = 1 ∧ (unif (X n)).pr (D · = 1) ≤ 1 / 2) : ¬LooksRandom μ := fun random => by
  obtain ⟨n, ⟨D, circuit, always, rarely⟩, secure, large⟩ :=
    (seen.and ((random 1).and (eventually_ge_atTop (size + 3)))).exists
  have gap := (le_abs_self _).trans (secure D (circuit.mono (by simp only [pow_one]; omega)))
  have small : (1 / (n ^ 1 : ℕ) : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by rw [pow_one]; exact_mod_cast (by omega : 3 ≤ n))
  linarith

variable (F : Type) [Field F] [Fintype F]

/-- An additive map onto the field vanishes on at most half of all points. -/
theorem pr_eq_zero_le_half {A : Type} [AddCommGroup A] [Finite A] {f : A → F} (add : ∀ x y, f (x + y) = f x + f y)
    (onto : ∀ y, ∃ x, f x = y) : (unif A).pr (f · = 0) ≤ 1 / 2 :=
  (pr_eq_of_unif (law_eq_unif_of_additive add onto) 0).trans_le
    (one_div_le_one_div_of_le two_pos (by exact_mod_cast Fintype.one_lt_card))

open Classical in
/-- The bit is sent in the clear. -/
def inClear : Encryption (Fin 0 → F) (Fin 0 → F) F2 (Fin 1 → F) where
  gen := .pure (0, 0)
  enc _ b := .pure fun _ => if b = 0 then 0 else 1
  dec _ c := some (if c 0 = 0 then 0 else 1)

/-- The ciphertext is a random field element. -/
def silent : Encryption (Fin 0 → F) (Fin 0 → F) F2 (Fin 1 → F) where
  gen := .pure (0, 0)
  enc _ _ := unif _
  dec _ _ := some 0

variable [Coded F] [Bits F]

/-- **Sending the bit in the clear is uniform and correct, and does not look random.** -/
theorem inClear_fails [Faithful F] : IsUniform F (fun _ => inClear F) ∧ PerfectlyCorrect (inClear F) ∧
    ¬LooksRandom fun _ => (inClear F).view fun _ => 0 := by
  classical
  refine ⟨isUniform_iff.2 ⟨?_, ?_, ?_⟩, fun keys _ b c encrypts => ?_, not_looksRandom (2 * len F) (.of_forall fun _ => ?_)⟩
  · simp only [inClear]
    polytime
  · simp only [inClear]
    polytime
  · simp only [inClear]
    polytime
  · obtain rfl : c = _ := by simpa [inClear] using encrypts
    rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [inClear]
  · refine ⟨fun view => if view.2 0 = 0 then 1 else 0, ?_, ?_, ?_⟩
    · simpa using HasCirc.eqTest (s := 0) (t := 0) (f := fun view : (Fin 0 → F) × (Fin 1 → F) => view.2 0)
        (IsProj.hasCirc (by fun_prop)) (IsProj.const 0).hasCirc
    · simp [inClear, Encryption.view, Law.pr_pure]
    · simpa using pr_eq_zero_le_half F (f := fun view : (Fin 0 → F) × (Fin 1 → F) => view.2 0) (fun _ _ => rfl)
        fun y => ⟨(0, fun _ => y), rfl⟩

/-- **Ignoring the bit is uniform and looks random, and is not correct.** -/
theorem silent_fails : IsUniform F (fun _ => silent F) ∧ (∀ b, LooksRandom fun _ => (silent F).view fun _ => b) ∧
    ¬PerfectlyCorrect (silent F) := by
  refine ⟨isUniform_iff.2 ⟨?_, ?_, ?_⟩, fun b => .of_eq fun _ => ?_, fun correct => ?_⟩
  · simp only [silent]
    polytime
  · simp only [silent]
    polytime
  · simp only [silent]
    polytime
  · exact law_eq_unif_of_inverse (f := fun c : Fin 1 → F => ((0 : Fin 0 → F), c)) Prod.snd (fun _ => rfl)
      fun _ => Prod.ext (Subsingleton.elim ..) rfl
  · simpa [silent] using correct (0, 0) (by simp [silent]) 1 0 (by simp [silent])

end OilAndVinegar.Sanity
