import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.GeneralTheorem.Parameters.EncryptionAndObfuscation
import ThreeXors.PublicKeys.CircuitFamilies.ObfuscatorsWithSecurityMargin

/-! # Fixing a good common random string

With a good string as advice, the obfuscators become perfectly correct circuits. This gives Theorems 11.1(b) and
11.2(b), as in the proof of Proposition 29.12. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Notions Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Unif Pke.Schemes

variable {c : ℕ} {H : ℕ → ℕ → Prop}

/-- For l, t ≤ 2^m there is a perfectly correct obfuscator with circuits of size 2^(k m). It is secure at level β - l
for every β for which the hypothesis `H m β` holds. -/
theorem exists_obfuscator_with_fixed_string (h : ObfI (budget id) (fun m => m + c) H) :
    ∃ k, ∀ m l t, l ≤ 2 ^ m → t ≤ 2 ^ m → 0 < m →
    ∃ O : CircuitObfuscation.Obfuscator l t, (∀ T, 2 ^ (k * m) ≤ T → O.Fits T) ∧ O.Keeps ∧
      ∀ β β' S, H m β → β' + l ≤ β → 0 < S → S ≤ 2 ^ β' → O.Hides S := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨w, r, b, O, time, good⟩ := h
  -- Obfuscation and evaluation have circuits of polynomial size.
  have hk := (PTime.const 4).mulNat (((time.inputs.addNat time.gates).addNat time.gates).powConst 2)
  obtain ⟨s₁, h₁, c₁⟩ := PTime.hasCirc
    (f := fun (a : ℕ × ℕ × ℕ) (q : V (w a) × V (4 * (a.2.1 + a.2.2 + a.2.2) ^ 2) × V (r a)) => (O a q.1).obf q.2)
    time.obf ((PSpace.cube time.pub).prod ((PSpace.cube hk).prod (.cube time.coins))) (.cube time.text)
  obtain ⟨s₂, h₂, c₂⟩ := PTime.hasCirc
    (f := fun (a : ℕ × ℕ × ℕ) (q : V (w a) × V (b a) × V a.2.1) => (O a q.1).eval q.2)
    time.eval ((PSpace.cube time.pub).prod ((PSpace.cube time.text).prod (.cube time.inputs))) (.cube time.gates)
  obtain ⟨k, bound⟩ :=
    (((((hk.addNat time.coins).addNat time.text).addNat time.inputs).addNat time.gates).pbound.add h₁).add h₂
  refine ⟨5 * k, fun m l t hl ht pos => ?_⟩
  -- At most half of the strings are bad, so there is a good one, y.
  have up := pow (show m ≤ m + c by omega)
  have few := good (m, l, t) (hl.trans up) (ht.trans up)
  have half : lv (2 ^ (m + c)) ≤ 1 / 2 ^ 1 := (lv_le (Nat.two_pow_pos _)).trans (le_of_eq (by unfold lv; norm_num))
  obtain ⟨y, fine⟩ := exists_not_of_rare (few.trans half)
  obtain ⟨errs, hides⟩ := not_not.1 fine
  -- Polynomial in the code means 2^O(m).
  have size : (Unif.Tree.node (budget id m) (Coded.enc (l, t))).size + 1 ≤ 2 ^ (5 * m) := by
    show (Coded.enc m).size + (Coded.enc (2 ^ m)).size + 1 + ((Coded.enc l).size + (Coded.enc t).size + 1) + 1 + 1 ≤ _
    simp only [size_enc_nat]
    have a := m.lt_two_pow_self
    have b := pow (show m + 4 ≤ 5 * m by omega)
    rw [pow_add] at b
    omega
  have all := (bound (m, l, t)).trans ((pow_le_pow_mul size k).trans_eq (congrArg _ (mul_right_comm ..)))
  dsimp only at all
  -- Hardwire y.
  refine ⟨GateRows.ofObf (O (m, l, t) y), fun T hT => GateRows.ofObf_fits (by omega) (by omega) (by omega)
    (((c₁ (m, l, t)).comp_proj (f := fun p => (y, p)) ((IsProj.const _).prodMk .id)).mono (by omega))
    (((c₂ (m, l, t)).comp_proj (f := fun p => (y, p)) ((IsProj.const _).prodMk .id)).mono (by omega)),
    GateRows.ofObf_keeps errs, fun β β' S hyp le S0 hS => _root_.Schemes.hides_mono (GateRows.ofObf_hides
      (hides_le (hides β hyp) (pow (by omega)) ?_)) S0 hS⟩
  have := loss_lv (Z := 2 ^ l) (β := β') (L := β) le_rfl le
  rwa [Nat.cast_pow, Nat.cast_two] at this

/-- At a scale m that is linear in log t, the size 2^(k m) is polynomial in t. -/
theorem size_at_logarithmic_scale_le {k D t : ℕ} (two : 2 ≤ t) : 2 ^ (k * (D * Nat.log 2 t + 1)) ≤ t ^ (k * D + k) := by
  rw [show k * (D * Nat.log 2 t + 1) = Nat.log 2 t * (k * D) + k by ring, pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _) (Nat.pow_le_pow_left two _)

/-- Theorem 11.1(b). Take the scale m = log t + 1, whatever the number A log t of inputs is. The loss 2^l is polynomial
in t, so a higher polynomial level pays for it. -/
theorem shortObfuscation_of_polynomial_levels (h : ObfI (budget id) (fun m => m + c) H)
    (T : ∀ q, ∃ N, ∀ m ≥ N, H m (q * m)) : CircuitObfuscation.ShortObfuscation := by
  obtain ⟨k, fix⟩ := exists_obfuscator_with_fixed_string h
  obtain ⟨u, ident⟩ := GateRows.exists_identity_obfuscator
  refine ⟨k * 1 + k, fun A => ?_⟩
  have lt (t : ℕ) : t ≤ 2 ^ (1 * Nat.log 2 t + 1) := by rw [one_mul]; exact (Nat.lt_pow_succ_log_self one_lt_two t).le
  -- For the finitely many t with more inputs than gates, any correct obfuscator will do.
  have ex (t : ℕ) : ∃ O : CircuitObfuscation.Obfuscator (A * t.log2) t, O.Keeps ∧ (A * t.log2 ≤ t →
      (∀ T, 2 ^ (k * (1 * Nat.log 2 t + 1)) ≤ T → O.Fits T) ∧
      ∀ β β' S, H (1 * Nat.log 2 t + 1) β → β' + A * t.log2 ≤ β → 0 < S → S ≤ 2 ^ β' → O.Hides S) := by
    by_cases le : A * t.log2 ≤ t
    · obtain ⟨O, a, b, d⟩ := fix _ _ t (le.trans (lt t)) (lt t) (Nat.succ_pos _)
      exact ⟨O, b, fun _ => ⟨a, d⟩⟩
    · obtain ⟨O, -, b⟩ := ident (A * t.log2) t
      exact ⟨O, b, fun a => absurd a le⟩
  obtain ⟨O, hO⟩ := Classical.axiomOfChoice ex
  -- Security t^j and the loss t^A need the level (j + A) m.
  refine ⟨O, fun t => (hO t).1, fun j => eventually_atTop.1 ?_⟩
  obtain ⟨N, T⟩ := T (j + A)
  have short : ∀ᶠ t : ℕ in atTop, A * t.log2 ≤ t := by
    simp only [Nat.log2_eq_log_two]
    growth
  filter_upwards [tendsto_log_two.eventually_ge_atTop N, eventually_ge_atTop 2, short] with t large two short
  obtain ⟨fits, hides⟩ := (hO t).2 short
  refine ⟨fits _ (size_at_logarithmic_scale_le two),
    hides _ ((1 * Nat.log 2 t + 1) * j) _ (T _ (by omega)) ?_ (Nat.pow_pos (by omega)) (pow_le_pow_mul (lt t) j)⟩
  rw [Nat.log2_eq_log_two, add_mul j, mul_comm j]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- Theorem 11.2(b). Take the scale m = 4 s log t + 1. The level 2^(m/s) is then at least 2t, which pays for the loss
2^t. -/
theorem obfuscation_of_subexponential_level (h : ObfI (budget id) (fun m => m + c) H) {s N : ℕ} (hs : 0 < s)
    (T : ∀ m ≥ N, H m (2 ^ (m / s) + 1)) : CircuitObfuscation.Obfuscation := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨k, fix⟩ := exists_obfuscator_with_fixed_string h
  have lx (t : ℕ) : Nat.log 2 t ≤ s * 4 * Nat.log 2 t := Nat.le_mul_of_pos_left _ (by omega)
  have lt (t : ℕ) : t ≤ 2 ^ (s * 4 * Nat.log 2 t + 1) :=
    (Nat.lt_pow_succ_log_self one_lt_two t).le.trans (pow (Nat.succ_le_succ (lx t)))
  obtain ⟨O, hO⟩ := Classical.axiomOfChoice fun t => fix _ t t (lt t) (lt t) (Nat.succ_pos _)
  obtain ⟨N', large⟩ := eventually_atTop.1 (tendsto_log_two.eventually_ge_atTop (N + 1))
  refine ⟨O, k * (s * 4) + k + 2 ^ k, N' + 2, fun t => (hO t).1 _ ?_, fun t => (hO t).2.1, fun t ht => ?_⟩
  -- The circuits have polynomial size.
  · rcases Nat.lt_or_ge t 2 with small | two
    · have zero : Nat.log 2 t = 0 := by
        rw [← Nat.log2_eq_log_two]
        obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
        all_goals rfl
      rw [zero, mul_zero, zero_add, mul_one]
      omega
    · exact (size_at_logarithmic_scale_le two).trans
        (le_add_right (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)))
  -- The level is at least t² ≥ 2t.
  · have large := large t (by omega)
    have lx := lx t
    refine (hO t).2.2 _ t _ (T _ (by omega)) ?_ (Nat.two_pow_pos _) le_rfl
    have sq : t ^ 2 ≤ 2 ^ (4 * Nat.log 2 t) := pow_le_two_pow_mul_log (by omega) (by omega)
    have two : 2 * t ≤ t ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right t (by omega)
    have up := pow (show 4 * Nat.log 2 t ≤ (s * 4 * Nat.log 2 t + 1) / s from
      (Nat.le_div_iff_mul_le hs).2 (le_add_right (le_of_eq (by ring))))
    omega

end Pke.GeneralProof
