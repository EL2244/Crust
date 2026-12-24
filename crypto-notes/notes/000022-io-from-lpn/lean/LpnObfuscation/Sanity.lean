import LpnObfuscation.Main
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.Sanity
import Shared.Cryptography.PublicKey.Programs
import Shared.Quantum.Circuits.Indist

/-! # Tests of the definitions

The shared library has further tests. LPN is hard at the rate 1/2 (`lpn_half`). At lower rates, many samples are far from uniform,
so that the assumption is about computation (`lpn_far`). The usual quantum gates form a gate set (`isGateSet_standardGates`), and
quantum security against chosen ciphertexts implies classical security (`PostQuantumCCA.cca`). -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Shared.Quantum

/-! ## The assumption -/

/-- The assumption is not refuted by a trivial attacker. However many samples there are, a test that reads only `k` of them has
advantage at most `2 ^ (k - D)`, whatever its size. -/
theorem few_samples_reveal_nothing {D Q k S : ℕ} (μ : ℝ) (read : Fin k ↪ Fin Q) :
    ((lpn D Q μ).sample.map fun s => (s.1.submatrix read id, s.2 ∘ read)) ≈[S, 2 ^ k / 2 ^ D] unif _ := by
  have fewer : ((lpn D Q μ).sample.map fun s => (s.1.submatrix read id, s.2 ∘ read)) = (lpn D k μ).sample := by
    rw [lpn_sample_eq, lpn_sample_eq]; exact samples_restrict read
  rw [fewer, ← unif_prod_unif]
  exact lpn_few_equations

/-- Attackers can do linear algebra. Given somewhat more noiseless samples than there are secret bits, a circuit of polynomial
size has advantage almost 1/2. -/
theorem noise_is_needed {D Q : ℕ} {ε : ℝ} (enough : D ≤ Q)
    (h : (lpn D (Q + 1) 0).DecisionHard (21 * Q ^ 5 + 2 * D * Q + 2 * D + 1) ε) : 1 - 2 ^ D / 2 ^ Q ≤ 2 * ε :=
  (lpn_without_noise (lpn_search_of_decision h le_rfl one_half_pos le_rfl) enough).trans_eq (by ring)

/-- Quantum attackers can do what classical ones can. So the quantum assumption implies the classical one. -/
theorem QuantumHard.decisionHard {gates : Set QGate} {advice : Advice} {D Q S : ℕ} {μ ε : ℝ} (finite : IsGateSet gates)
    (h : QuantumHard gates advice (lpn D Q μ) (9 * S + 2) ε) : (lpn D Q μ).DecisionHard S ε := by
  have classical := QIndist.indist finite.contains h le_rfl
  rwa [← unif_prod_unif] at classical

/-! ## The conclusion -/

/-- Nothing is lost by taking as many inputs and outputs as gates. By padding, the obfuscator serves for circuits of every shape. -/
theorem obfuscation_for_all_circuits (h : ObfuscationExists (AtSize (2 ^ ·))) {l s m : ℕ → ℕ} (inputs : PolyTime l)
    (gates : Shared.PolyBounded s) (outputs : PolyTime m) :
    ∃ (p : ℕ → ℕ) (O : ∀ n, ProgramObfuscator (Str (l n)) (Str (m n)) (Str (p n))), ProgramObfuscator.IsEfficient O ∧
      AtSize (2 ^ ·) fun n S ε => (O n).Correct (s n) ε ∧ (O n).Hides (s n) S ε := by
  obtain ⟨_, O, efficient, secure⟩ := h
  obtain ⟨N, p, padded, -, efficient, larger, correct, hides⟩ := efficient.exists_programs (fun n => Str (l n))
    (fun n => Str (m n)) (b := fun n => n) gates .id (.cube inputs.ptime) (.cube outputs.ptime)
  obtain ⟨n₀, secure⟩ := Filter.eventually_atTop.1 secure
  refine ⟨p, padded, efficient, Filter.eventually_atTop.2 ⟨n₀, fun n large => ?_⟩⟩
  have secure := secure (N n) (large.trans (larger n))
  have size := two_pow_le (larger n)
  have error : (1 / (2 ^ N n : ℕ) : ℝ) ≤ 1 / (2 ^ n : ℕ) := by push_cast; exact inv_two_pow_le (larger n)
  exact ⟨(correct n _ secure.1).mono error, (hides n _ _ secure.2).mono size error⟩

/-- Without extra time, our notion of obfuscation is the library's. -/
theorem obfuscationExistsIn_one {L : Level} : ObfuscationExistsIn (fun _ => 1) L ↔ ObfuscationExists L := by
  simp only [ObfuscationExistsIn, ObfuscationExists, obfuscatorRunsIn_one_iff]

/-- The library's form of the assumption is stronger, since the attacker gets as many samples as it has gates. Under it, the
constant `C` disappears. -/
theorem obfuscation_from_lpn {δ : ℝ} (pos : 0 < δ) (lt : δ < 1) (hard : DecisionLPN Subexponentially fun D => D ^ (-δ)) :
    ObfuscationExists (AtSize (2 ^ ·)) :=
  let ⟨C, conclusion⟩ := main_theorem δ pos lt
  conclusion (hard.samples (m := (· ^ C)) (by fun_prop))

/-! ## The definitions of this project

Correctness and security alone are met by the truth table, so the content of a conclusion lies in the running time, which the truth
table fails. Programs that err, or that show a bit of the circuit, fail whatever the running time. -/

theorem Attackers.indist_self (V : Attackers) {X : Type} [Bits X] (μ : Law X) (S : ℕ) : V.Indist S 0 μ μ := by
  cases V
  exacts [Cryptography.Indist.refl μ, QIndist.refl μ]

theorem Attackers.indist_classical (V : Attackers) {X : Type} [Bits X] {μ ν : Law X} {S T : ℕ} {ε : ℝ}
    (h : V.Indist T ε μ ν) (size : 9 * S + 2 ≤ T) : μ ≈[S, ε] ν := by
  cases V with
  | classical => exact Cryptography.Indist.mono h (by omega) le_rfl
  | quantum _ finite => exact QIndist.indist finite.contains h size

/-- At the rate 1/2 the assumption holds against every kind of attacker. -/
theorem lpnHard_half (V : Attackers) (D Q L : ℕ) : V.LpnHard D Q (1 / 2) L := by
  have uniform : (lpn D Q (1 / 2)).sample = unif _ := by
    rw [← unif_prod_unif, NoisyEquations.sample_eq, Law.prod]
    refine Law.bind_congr _ fun A => (Law.bind_congr _ fun s => ?_).trans (Law.bind_const _ _)
    rw [lpn, bernoulli_half]
    exact law_comp (law_add_left (Matrix.mulVec A s)) (Prod.mk A)
  rw [Attackers.LpnHard, uniform]
  exact (V.indist_self _ _).mono le_rfl (by positivity)

/-- Without noise it fails against every kind of attacker. -/
theorem not_lpnHard_zero (V : Attackers) {D L : ℕ} (level : 9 * (21 * (D + 1) ^ 5 + 2 * D * (D + 1) + 2 * D + 1) + 2 ≤ 2 ^ L) :
    ¬V.LpnHard D (D + 2) 0 L := fun h => by
  have classical := V.indist_classical h level
  rw [← unif_prod_unif] at classical
  have key := noise_is_needed (Q := D + 1) D.le_succ classical
  have large : (8 : ℝ) ≤ 2 ^ L := by exact_mod_cast le_trans (by have := Nat.pow_pos (n := 5) D.succ_pos; omega) level
  have half : (2 : ℝ) ^ D / 2 ^ (D + 1) = 1 / 2 := by rw [pow_succ]; field_simp
  have small : (1 : ℝ) / 2 ^ L ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) large
  linarith

/-- The truth table, with `t * 2 ^ l` bits, followed by the bit `extra C`. -/
def truthTable (l t : ℕ) (extra : Gates (Fin l) (Fin t) t → F2) : SetupObfuscator l t where
  stringLength := 0
  programLength := Fintype.card (Str l × Fin t) + 1
  given _ :=
    { obf := fun C => .pure (Fin.snoc (fun i => C.run ((Fintype.equivFin _).symm i).1 ((Fintype.equivFin _).symm i).2) (extra C))
      eval := fun p x k => p (Fintype.equivFin _ (x, k)).castSucc }

theorem truthTable_correct (l t : ℕ) (extra w) : ((truthTable l t extra).given w).Correct 0 := fun C =>
  (Law.pr_eq_zero_iff.2 fun p hp => by
    obtain rfl := Finset.mem_singleton.1 (Law.support_pure _ ▸ hp)
    exact not_not.2 (funext₂ fun x k => by simp [truthTable])).le

/-- The truth table never errs and hides everything. -/
theorem truthTable_good (V : Attackers) (l t S : ℕ) : V.GoodSetup (truthTable l t 0) S 0 :=
  (Law.pr_eq_zero _ fun w => not_not.2 ⟨truthTable_correct l t 0 w, fun C C' same => by
    simp only [truthTable, same, Pi.zero_apply]; exact V.indist_self _ _⟩).le

/-- With one bit of the circuit added, it still never errs, but it does not hide. -/
theorem one_bit_is_too_much (V : Attackers) (l t : ℕ) {S : ℕ} {ε : ℝ} (size : 2 ≤ S) (lt : ε < 1) :
    ¬V.GoodSetup (truthTable l (t + 1) fun C => C.op 0 0 0) S ε := fun h => by
  let C (b : F2) : Gates (Fin l) (Fin (t + 1)) (t + 1) :=
    ⟨fun _ _ _ => b, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl 0)⟩
  refine absurd (h.trans' (Law.pr_eq_one _ fun w good => ?_).ge) (not_le.2 lt)
  have gap := V.indist_classical (S := 0) (good.2 (C 1) (C 0) rfl) size (· (Fin.last _)) (IsProj.apply _).hasCirc
  refine absurd gap (not_le.2 (lt.trans_eq ?_))
  simp [truthTable, C, Law.pr_pure]

/-- An obfuscator that ignores the circuit hides it, but errs. -/
theorem ignoring_the_circuit_errs {l t : ℕ} {P : Type} {O : Obfuscator l (t + 1) (t + 1) P} (blind : ∀ C C', O.obf C = O.obf C')
    {δ : ℝ} (h : O.Correct δ) : 1 / 2 ≤ δ := by
  let C (b : F2) : Gates (Fin l) (Fin (t + 1)) (t + 1) :=
    ⟨fun _ _ _ => 0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl b)⟩
  have zero := h (C 0)
  have one := h (C 1)
  rw [blind (C 1) (C 0)] at one
  have either := (O.obf (C 0)).pr_or_le (fun p => O.eval p ≠ (C 0).run) fun p => O.eval p ≠ (C 1).run
  rw [Law.pr_eq_one _ fun p => by
    by_contra both
    rw [not_or, not_not, not_not] at both
    exact zero_ne_one (congrFun (congrFun (both.1.symm.trans both.2) 0) 0)] at either
  linarith

/-- A good string exists. With it fixed, the obfuscator never errs and is secure. -/
theorem Attackers.GoodSetup.exists_string {V : Attackers} {l t S : ℕ} {O : SetupObfuscator l t} {ε : ℝ}
    (h : V.GoodSetup O S ε) (lt : ε < 1) : ∃ w, (O.given w).Correct 0 ∧ V.Hides (O.given w) S ε := by
  by_contra none
  exact absurd (h.trans' (Law.pr_eq_one _ fun w good => none ⟨w, good⟩).ge) (not_le.2 lt)

/-- The running time bounds the length of the programs. -/
theorem ObfuscatorRunsIn.short {α γ : Type} [Coded α] {T l s m p : α → ℕ} {O : ∀ a, Obfuscator (l a) (s a) (m a) (Str (p a))}
    (h : ObfuscatorRunsIn T O) {e : γ → Complexity.Tree} {a : γ → α} (ha : PTime e a) (time : PBound e fun c => T (a c))
    (hs : PTime e fun c => s (a c)) (hm : PTime e fun c => m (a c)) : PBound e fun c => p (a c) := by
  obtain ⟨coins, g, few, fast, -⟩ := h.obf
  have few := few.ptime ha time
  have input : PTime e fun c => (⟨a c, ⟨fun _ _ _ => 0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0),
      fun _ => .inr (.inl 0)⟩, fun _ => 0⟩ : Σ a, Gates (Fin (l a)) (Fin (m a)) (s a) × Str (coins a)) := by ptime
  exact (PTime.of_listed_fin (PolyTimeIn.ptime fast input time).listed).pbound

/-- In quasi-polynomial time the programs are shorter than `2 ^ n` bits, so the attackers of Theorem 1.2 can read them whole. -/
theorem quasiPolynomial_programs_are_short {A : ℕ} {p : ℕ → ℕ} {O : ∀ n, Obfuscator n n n (Str (p n))}
    (h : ObfuscatorRunsIn (quasiPolynomial A) O) : ∀ᶠ n in Filter.atTop, p n < 2 ^ n := by
  have size : PTime (paddedBy (quasiPolynomial A)) fun n : ℕ => n := .paddedBy_self
  obtain ⟨c, short⟩ := pbound_paddedBy_iff.1 (h.short size (PTime.paddedBy_bound _).pbound size size)
  filter_upwards [show ∀ᶠ n : ℕ in Filter.atTop, (2 * n + 1 + 2 ^ n.log2 ^ A + 1) ^ c < 2 ^ n by growth] with n room
  exact (short n).trans_lt (by rwa [codeLength_eq, size_enc_nat, quasiPolynomial])

/-- The truth table is too long for that time. -/
theorem truthTable_is_too_slow (A : ℕ) : ¬ObfuscatorRunsIn (quasiPolynomial A) fun n => (truthTable n n 0).given 0 := fun h => by
  obtain ⟨n, short, pos⟩ := ((quasiPolynomial_programs_are_short h).and (Filter.eventually_gt_atTop 0)).exists
  have long : 2 ^ n ≤ 2 ^ n * n := Nat.le_mul_of_pos_right _ pos
  simp [truthTable] at short
  omega

/-- For short inputs, one exponent `c` bounds the programs for every `k`, while a truth table has about `n ^ k` bits. -/
theorem SetupRunsIn.short {O : ∀ a : ℕ × ℕ, SetupObfuscator a.1 a.2} (h : SetupRunsIn (fun _ => 1) O) :
    ∃ c, ∀ l t, (O (l, t)).programLength ≤ (2 * l + 2 * t + 4) ^ c := by
  have string := (h.string.polyTime (.const 1)).ptime
  have index : PTime (enc : ℕ × ℕ → _) fun a => (⟨a, fun _ => 0⟩ : Σ a, Str (O a).stringLength) := by ptime
  obtain ⟨c, short⟩ := h.given.short index (.const 1) PTime.self.snd PTime.self.snd
  refine ⟨c, fun l t => (short (l, t)).trans_eq (congrArg (· ^ c) ?_)⟩
  change (enc l).size + (enc t).size + 1 + 1 = _
  simp only [size_enc_nat]
  omega

end LpnObfuscation
