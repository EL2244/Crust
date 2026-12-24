import AlekhnovichSize.Tightness.Table
import AlekhnovichSize.Tightness.Security

/-! # The KEM of Section 2 at one value of the security parameter -/

noncomputable section
namespace AlekhnovichSize.Tightness
open Complexity Cryptography Matrix Real

section
variable {P : Exchange} {lam S T : ℕ} {δ ε : ℝ} {encode : Str lam → P.Table} {decode : P.Table → Str lam}

/-- The recipient decodes a codeword plus the noise. -/
theorem usualKEM_failure_le (corrects : ∀ x, ((noiseLaw P).pr fun Z => decode (encode x + Z) ≠ x) ≤ δ) :
    (usualKEM P encode decode).failure ≤ δ := by
  have received (A e f key) : Function.curry ((Function.uncurry (P.sharedBits (P.publicKey A e) f + encode key) ∘
      finProdFinEquiv.symm) ∘ finProdFinEquiv) + P.noisyBits e (P.syndromes A f) = encode key + P.noise e f := by
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Function.curry_uncurry, P.sharedBits_eq,
      add_assoc (P.noisyBits _ _), add_add_cancel_middle, add_comm]
  refine Law.ex_le_const _ fun A => le_trans (le_of_eq ?_) ((unif (Str lam)).ex_le_const corrects)
  simp only [usualKEM, Law.ex_map, Law.pr_pure, received]
  simp only [noiseLaw, Law.pr_eq, Law.ex_map, Law.ex_prod, Law.ex_comm (unif (Str lam))]

theorem hasCirc_hint (X : P.Table) :
    HasCirc (fun V => Function.uncurry (V + X) ∘ finProdFinEquiv.symm) (P.ℓB * P.ℓA) :=
  (HasCirc.pi_const fun x => IsProj.op (· + ·) (f := fun V : P.Table => V (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2)
    (by fun_prop) (.const _)).mono (by simp)

theorem usualKEM_encapsGates : HasGates (usualKEM P encode decode).encaps (P.ℓB * P.ℓA) := by
  intro f mem
  obtain ⟨key, -, rfl⟩ := Law.mem_support_map.1 mem
  exact (hasCirc_hint _).prodMk ((IsProj.const key).hasCirc (s := 0))

theorem usualKEM_decapsGates (small : HasCirc decode S) (few : P.ℓA ≤ P.n ∧ P.ℓB ≤ P.n) :
    HasGates (usualKEM P encode decode).decaps (5 * (P.n ^ 5 + S)) := by
  intro f mem
  obtain rfl := Finset.mem_singleton.1 (Law.support_pure _ ▸ mem)
  let Input := P.Setup × (Fin P.ℓA → Str P.n) × (Fin P.ℓB → Str P.kB) × Str (P.ℓB * P.ℓA)
  have hint : Steps P.n S 0 fun (p : Input) j i => p.2.2.2 (finProdFinEquiv (j, i)) := .wiring (by fun_prop)
  have backs : Steps P.n S 0 fun (p : Input) i x => p.2.1 i (Fin.natAdd P.kA x) := .wiring (by fun_prop)
  have syndromes : Steps P.n S 0 fun p : Input => p.2.2.1 := .wiring (by fun_prop)
  have hA : Fintype.card (Fin P.ℓA) ≤ P.n := by simpa using few.1
  have hB : Fintype.card (Fin P.ℓB) ≤ P.n := by simpa using few.2
  exact (Steps.call small le_rfl (hint.of.addMatrix (backs.of.mulVecEach syndromes hA (by simp) hB).of hB hA)).le (by decide)

/-- A table that looks uniform is a one-time pad. -/
theorem usualKEM_secure (h : (P.senderErrors.bind fun f => P.recipientErrors.bind fun e => law fun A =>
      (A, P.publicKey A e, P.syndromes A f, P.sharedBits (P.publicKey A e) f)) ≈[T + P.ℓB * P.ℓA + 2 * lam, ε] unif _) :
    Unpredictable (usualKEM P encode decode).session T (1 / 2 ^ lam + ε) := by
  intro (find : P.Setup × (Fin P.ℓA → Str P.kA) × (Fin P.ℓB → Str P.kB) × Str (P.ℓB * P.ℓA) → Str lam) (small : HasCirc find T)
  let View := P.Setup × (Fin P.ℓA → Str P.kA) × (Fin P.ℓB → Str P.kB) × P.Table
  let guess (X : P.Table) (v : View) := find (v.1, v.2.1, v.2.2.1, Function.uncurry (v.2.2.2 + X) ∘ finProdFinEquiv.symm)
  have test (key : Str lam) : HasCirc (fun v => if guess (encode key) v = key then (1 : F2) else 0) (T + P.ℓB * P.ℓA + 2 * lam) := by
    have v := IsProj.id (α := View)
    exact ((small.comp ((v.fst.hasCirc (s := 0)).prodMk ((v.snd.fst.hasCirc (s := 0)).prodMk
      ((v.snd.snd.fst.hasCirc (s := 0)).prodMk ((hasCirc_hint _).comp_proj v.snd.snd.snd))))).eqTest
      ((IsProj.const key).hasCirc (s := 0))).mono (by simp)
  have pad (X : P.Table) (key) : (unif View).pr (guess X · = key) = (law (guess 0)).mass key := by
    refine Eq.trans (Law.pr_congr _ fun v => ?_) (pr_unif_comp (law_add_right ((0, 0, 0, X) : View)) (guess 0 · = key))
    simp only [guess, View, Prod.fst_add, Prod.snd_add, add_zero]
  have key := (le_abs_self _).trans (h.prob (unif (Str lam)) test)
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at key
  rw [Law.ex_congr _ fun key => pad (encode key) key, ex_unif _ (Law.mass _), Law.sum_mass, card_str, sub_le_iff_le_add'] at key
  push_cast at key
  refine le_trans (le_of_eq ?_) key
  change ((unif _).ex fun A => P.recipientErrors.ex fun e => P.senderErrors.ex fun f => (unif (Str lam)).pr fun key =>
    guess (encode key) (A, P.publicKey A e, P.syndromes A f, P.sharedBits (P.publicKey A e) f) = key) = _
  simp only [Law.pr_eq, Law.ex_bind, ex_law, Law.ex_comm (unif (Str lam))]
  simp only [Law.ex_comm (unif P.Setup) P.recipientErrors, Law.ex_comm (unif P.Setup) P.senderErrors,
    Law.ex_comm P.recipientErrors P.senderErrors]

end

variable {k ℓ ℓ' t lam : ℕ} {s : ℝ}

/-- Deleting `2ℓ` columns from a code of rate one half costs one bit of security. -/
theorem bitSecure_shorten (h : BitSecure s (LooksUniform (k + ℓ) (fixedWeight (2 * (k + ℓ)) t))) (lt : t < k)
    (few : 4 * (t * ℓ) ≤ k) : BitSecure (s - 1) (LooksUniform (k + ℓ) (fixedWeight (k + k) t)) := by
  rw [show 2 * (k + ℓ) = k + k + 2 * ℓ by ring] at h
  have errorFree : (1 / 2 : ℝ) ≤ (k + k).choose t / (k + k + 2 * ℓ).choose t := by
    have lt' : (t : ℝ) < k := by exact_mod_cast lt
    have few' : (4 * (t * ℓ) : ℝ) ≤ k := by exact_mod_cast few
    have k0 := k.cast_nonneg (α := ℝ)
    have ℓ0 := ℓ.cast_nonneg (α := ℝ)
    have rest : (0 : ℝ) < k + k + 2 * ℓ - t := by linarith
    refine le_trans ?_ (ratio_pow_le_choose_div_choose (by omega) (by omega))
    push_cast
    rw [show (k + k - t) / (k + k + 2 * ℓ - t) = (1 - 2 * ℓ / (k + k + 2 * ℓ - t) : ℝ) by rw [one_sub_div rest.ne']; congr 1; ring]
    refine le_trans ?_ (one_sub_mul_le_one_sub_pow (by rw [div_le_iff₀ rest]; linarith) t)
    linarith [show (t * (2 * ℓ / (k + k + 2 * ℓ - t)) : ℝ) ≤ 1 / 2 by rw [← mul_div_assoc, div_le_iff₀ rest]; linarith]
  exact fun T one => Indist.mono ((h T one).shorten (by omega) errorFree) le_rfl
    (le_of_eq (by rw [rpow_sub two_pos, rpow_one]; field_simp))

/-- The KEM meets the hypotheses of the size bound, if syndromes look uniform with `O(lg λ)` bits of security to spare. -/
theorem usualKEM_achieves {encode : Str lam → Fin ℓ' → Str ℓ} {decode : (Fin ℓ' → Str ℓ) → Str lam}
    (looks : BitSecure s (LooksUniform (k + ℓ) (fixedWeight (k + k) t))) (spare : 50000 * ((lam : ℝ) ^ 3) ^ 7 ≤ 2 ^ (s - lam))
    (small : HasCirc decode (lam ^ 15)) (large : 10 ≤ lam ∧ lam ≤ k ∧ k + k ≤ lam ^ 3)
    (vectors : 0 < ℓ ∧ ℓ ≤ ℓ' ∧ 2 * ℓ' ≤ k) (weight : 0 < t ∧ 2 * t ≤ k) :
    (usualKEM (.square k ℓ ℓ' t) encode decode).Achieves lam 16 := by
  have lam_pow {e : ℕ} (le : e ≤ 16) : lam ^ e ≤ lam ^ 16 := Nat.pow_le_pow_right (by omega) le
  have n_pow {e e' : ℕ} (le : e ≤ e') : (k + k) ^ e ≤ (k + k) ^ e' := Nat.pow_le_pow_right (by omega) le
  have few : ℓ ≤ k + k := by omega
  have few' : ℓ' ≤ k + k := by omega
  have table : ℓ' * ℓ ≤ (k + k) ^ 2 := sq (k + k) ▸ Nat.mul_le_mul few' few
  -- Both reductions have at most `6000 n⁶ T` gates, and lose at most a factor `8 ℓ'`.
  have size {T : ℕ} (one : 1 ≤ T) :
      100 * ((k + k) ^ 5 + (T + ℓ' * ℓ + 2 * lam + 10 * (k + k) ^ 5)) + ℓ' * (4 * (k + k) ^ 5) ≤ 6000 * ((k + k) ^ 6 * T) := by
    have h₁ : (k + k) ^ 6 ≤ (k + k) ^ 6 * T := Nat.le_mul_of_pos_right _ one
    have h₂ : T ≤ (k + k) ^ 6 * T := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have h₃ : ℓ' * (k + k) ^ 5 ≤ (k + k) ^ 6 := (Nat.mul_le_mul_right _ few').trans (pow_succ' ..).ge
    have := n_pow (show 5 ≤ 6 by omega)
    have := n_pow (show 2 ≤ 6 by omega)
    have := (pow_one _).ge.trans (n_pow (show 1 ≤ 6 by omega))
    rw [mul_left_comm ℓ']
    omega
  have reduction {T : ℕ} (one : 1 ≤ T) : ∃ η : ℝ, 0 ≤ η ∧ 8 * (ℓ' * η) ≤ T / 2 ^ (lam : ℝ) ∧
      LooksUniform (k + ℓ) (fixedWeight (k + k) t) (6000 * ((k + k) ^ 6 * T)) η := by
    refine ⟨_, by positivity, ?_, looks _ (by have := size one; omega)⟩
    have hn : ((k + k : ℕ) : ℝ) ≤ (lam : ℝ) ^ 3 := by exact_mod_cast large.2.2
    have hℓ : (ℓ' : ℝ) ≤ (lam : ℝ) ^ 3 := (Nat.cast_le.2 few').trans hn
    calc _ = 48000 * (((k + k : ℕ) : ℝ) ^ 6 * ℓ') * (T / 2 ^ s) := by push_cast; ring
      _ ≤ 50000 * (((lam : ℝ) ^ 3) ^ 6 * (lam : ℝ) ^ 3) * (T / 2 ^ s) := by gcongr; norm_num
      _ ≤ 2 ^ (s - lam) * (T / 2 ^ s) := mul_le_mul_of_nonneg_right (by rwa [← pow_succ]) (by positivity)
      _ = _ := by rw [rpow_sub two_pos]; field_simp
  have hard : BitSecure lam (Unpredictable (SD (k + k) k t)) := fun T one => by
    obtain ⟨η, η0, loss, h⟩ := reduction one
    refine (LooksUniform.unpredictable (Indist.mono h (by have := size one; omega) le_rfl) vectors.1 few).mono le_rfl ?_
    linarith [le_mul_of_one_le_left η0 (show (1 : ℝ) ≤ ℓ' by exact_mod_cast vectors.1.trans_le vectors.2.1)]
  exact {
    admissible := by constructor <;> dsimp only [Exchange.n] <;> omega
    length := large.2.2.trans (lam_pow (by omega))
    encapsGates := fun f mem => (usualKEM_encapsGates f mem).mono
      (table.trans ((Nat.pow_le_pow_left large.2.2 2).trans ((pow_mul ..).ge.trans (lam_pow (by omega)))))
    decapsGates := fun f mem => (usualKEM_decapsGates (P := .square k ℓ ℓ' t) small ⟨few, few'⟩ f mem).mono
      (by linarith only [Nat.pow_le_pow_left large.2.2 5, Nat.mul_le_mul_left (lam ^ 15) large.1])
    longKey := le_rfl
    secure := fun T one =>
      let ⟨_, η0, loss, h⟩ := reduction one
      usualKEM_secure ((exchange_looks_uniform h (by omega) (by omega) (size one)).mono le_rfl
        (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 vectors.2.1) η0]))
    recipientHard := hard
    senderHard := hard }

end AlekhnovichSize.Tightness
