import AlekhnovichSize.Definitions
import AlekhnovichSize.Background.Circuits
import AlekhnovichSize.Background.Sparse

/-!
# Reduction to one parity (Lemma B.4, Step 2)

Decryption must draw on some ciphertext `(B f, Y f + b c)`, by a hybrid argument, and on some parity `v` of its last `ℓ` bits,
by Fourier inversion. So for the word `y = v Y`, the recipient predicts the pad `⟨y, f⟩` from the syndrome `B f`. An
eavesdropper cannot, since the pad hides the message. The rest of the proof uses nothing else about the scheme.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Cube Finset Matrix

variable {k T W : ℕ} {ε α : ℝ}

/-- The correlation of the guess `D (B f)` with the pad `⟨y, f⟩`, for an error `f` drawn from `χ`. -/
def padCorrelation (χ : Law (Str (2 * k))) (B : Words k k) (y : Str (2 * k)) (D : Str k → F2) : ℝ :=
  χ.ex fun f => bitSign (y ⬝ᵥ f + D (B *ᵥ f))

/-- The usual rule of decryption, `⟨z, B f⟩`, is off by `⟨z B + y, f⟩`. -/
theorem padCorrelation_linear (χ : Law (Str (2 * k))) (B : Words k k) (y : Str (2 * k)) (z : Str k) :
    padCorrelation χ B y (z ⬝ᵥ ·) = χ.bias (z ᵥ* B + y) :=
  χ.ex_congr fun f => by simp only [add_dotProduct, dotProduct_mulVec, add_comm]

theorem padCorrelation_le_one (χ : Law (Str (2 * k))) (B y D) : padCorrelation χ B y D ≤ 1 :=
  χ.ex_le_const fun _ => (le_abs_self _).trans (abs_bitSign _).le

/-- The circuit `key` makes a public word `y` from `B`. Circuits with `T` gates that see `B`, `y` and `B f` have correlation at
most `ε` with the pad `⟨y, f⟩`. -/
def PadHidden (χ : Law (Str (2 * k))) (key : Randomized (Words k k) (Str (2 * k))) (T : ℕ) (ε : ℝ) : Prop :=
  ∀ guess : Words k k × Str (2 * k) × Str k → F2, HasCirc guess T →
    (key.ex fun y => (unif _).ex fun B => padCorrelation χ B (y B) fun σ => guess (B, y B, σ)) ≤ ε

namespace OneBitScheme
variable (E : OneBitScheme k)

/-- The law of one error vector of the sender's. -/
abbrev noise : Law (Str (2 * k)) := bernoulliBits (Fin (2 * k)) E.p

/-- The sum `v Y` of words of the public key. -/
def word (v : Str E.ℓ) : Randomized (Words k k) (Str (2 * k)) := E.recipient.map fun C B => v ᵥ* C.1 B

/-- The ciphertexts with errors `f`, of which the first `m` encrypt 1 and the others 0. -/
private def hybrid (B : Words k k) (Y : Words E.ℓ k) (f : Fin E.h → Str (2 * k)) (m : ℕ) (j : Fin E.h) : Str k × Str E.ℓ :=
  (B *ᵥ f j, Y *ᵥ f j + if j < m then E.c else 0)

/-- The bias of the recipient's output on such ciphertexts. -/
private def hybridBias (m : ℕ) : ℝ :=
  E.recipient.ex fun C => (unif _).ex fun B => (E.noise.iid _).ex fun f => bitSign (C.2 (B, E.hybrid B (C.1 B) f m))

private theorem correlation_eq : E.correlation = (E.hybridBias 0 - E.hybridBias E.h) / 2 := by
  simp only [correlation, hybridBias, ← Law.ex_sub, ← Law.ex_div_const]
  refine Law.ex_congr _ fun C => Law.ex_congr _ fun B => ?_
  unfold hybrid
  simp [ex_unif_F2, encrypt, Law.iid, Law.pi_map, bitSign_add, Law.ex_div_const, Law.ex_add, Law.ex_neg, sub_eq_add_neg]

/-- The recipient's predictor for the pad. It makes up the other ciphertexts, puts `(σ, u)` in place `i` for a uniform `u`,
decrypts, and adds `⟨v, u⟩`. It is drawn together with the circuit for `v Y`. -/
private def predictor (i : Fin E.h) (v : Str E.ℓ) : Law ((Words k k → Str (2 * k)) × (Words k k × Str k → F2)) :=
  E.recipient.bind fun C => (E.noise.iid _).bind fun f => (unif (Str E.ℓ)).map fun u =>
    (fun B => v ᵥ* C.1 B, fun x => C.2 (x.1, Function.update (E.hybrid x.1 (C.1 x.1) f i) i (x.2, u)) + v ⬝ᵥ u)

/-- One step of the hybrid argument, expanded in the parities `v`. Only those with `⟨v, c⟩ = 1` contribute. -/
private theorem hybridBias_sub (i : Fin E.h) : E.hybridBias i - E.hybridBias (i + 1) = ∑ v, (1 - bitSign (v ⬝ᵥ E.c)) *
    (E.predictor i v).ex fun C => (unif _).ex fun B => padCorrelation E.noise B (C.1 B) fun σ => C.2 (B, σ) := by
  simp only [hybridBias, predictor, padCorrelation, Law.ex_bind, Law.ex_map, Law.ex_comm (unif (Str E.ℓ)),
    Law.ex_comm (E.noise.iid (Fin E.h)) (unif (Words k k))]
  simp only [← Law.ex_const_mul, ← Law.ex_sum, ← Law.ex_sub]
  refine Law.ex_congr _ fun C => Law.ex_congr _ fun B => (Law.ex_pi_update _ i _).trans
    (Law.ex_congr _ fun f => Law.ex_congr _ fun g => ?_)
  let R (u : Str E.ℓ) := bitSign (C.2 (B, Function.update (E.hybrid B (C.1 B) f i) i (B *ᵥ g, u)))
  have place {m : ℕ} (hm : m = i ∨ m = i + 1) : bitSign (C.2 (B, E.hybrid B (C.1 B) (Function.update f i g) m)) =
      R (C.1 B *ᵥ g + if i < m then E.c else 0) := by
    refine congrArg (fun ct => bitSign (C.2 (B, ct))) (funext fun j => ?_)
    by_cases h : j = i
    · simp [h, hybrid]
    have : j.val < m ↔ j.val < i := by have := Fin.val_ne_of_ne h; omega
    simp only [hybrid, Function.update_of_ne h, this]
  rw [place (.inl rfl), place (.inr rfl), ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), add_zero,
    ← sum_coeffAt_mul_bitSign R, ← sum_coeffAt_mul_bitSign R, ← sum_sub_distrib, Law.ex_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [coeffAt, ← Law.ex_mul_const, ← Law.ex_sub, dotProduct_add, bitSign_add, dotProduct_mulVec, R]
  exact Law.ex_congr _ fun u => by ring

private theorem predictor_gates (size : E.HasSize W) (short : E.ℓ ≤ 2 * k) (pos : 0 < k) (i v) :
    ∀ C ∈ (E.predictor i v).support, HasCirc C.1 (100 * W ^ 6) ∧ HasCirc C.2 (100 * W ^ 6) := by
  simp only [predictor, Law.mem_support_bind, Law.mem_support_map]
  rintro _ ⟨C, hC, f, -, u, -, rfl⟩
  obtain ⟨keygen, decrypt⟩ := size.recipient C hC
  have length := size.length
  have h₁ : W ≤ W ^ 5 := Nat.le_self_pow (by omega) _
  have h₅ : W ^ 5 ≤ W ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have one (j) : HasCirc (fun B => E.hybrid B (C.1 B) f i j) (6 * (W ^ 5 + W)) := by unfold hybrid; circuit [keygen]
  have all : HasCirc (fun x : Words k k × Str k => Function.update (E.hybrid x.1 (C.1 x.1) f i) i (x.2, u)) (12 * W ^ 6) := by
    refine (((HasCirc.pi_const one).comp_proj IsProj.id.fst).share (t := 0)
      (g := fun x => Function.update x.2 i (x.1.2, u)) (IsProj.hasCirc (by fun_prop))).mono ?_
    calc _ ≤ W * (12 * W ^ 5) := Nat.mul_le_mul (by simpa using size.sender) (by omega)
      _ = _ := by ring
  constructor
  · exact HasCirc.mono (s := 3 * (W ^ 5 + W)) (by dsimp only; circuit [keygen]) (by omega)
  · exact (HasCirc.op (· + ·) (decrypt.comp (IsProj.id.fst.hasCirc (s := 0) |>.prodMk all))
      ((IsProj.const _).hasCirc (s := 0))).mono (by omega)

/-- A scheme that decrypts sends at least one ciphertext. -/
theorem h_pos (decrypts : 0 < E.correlation) : 0 < E.h :=
  Nat.pos_of_ne_zero fun zero => by simp [correlation_eq, zero] at decrypts

/-- **The recipient predicts one pad.** For some sum `v Y` of the key's words that carries the message, the recipient's coins
determine a small circuit that predicts the pad from the syndrome, with correlation `α / (2^ℓ h)`. -/
theorem exists_predictor (size : E.HasSize W) (short : E.ℓ ≤ 2 * k) (pos : 0 < k) (α_pos : 0 < α) (decrypts : α ≤ E.correlation) :
    ∃ (v : Str E.ℓ) (ρ : Law ((Words k k → Str (2 * k)) × (Words k k × Str k → F2))),
      v ⬝ᵥ E.c = 1 ∧ ρ.map Prod.fst = E.word v ∧ (∀ C ∈ ρ.support, HasCirc C.1 (100 * W ^ 6) ∧ HasCirc C.2 (100 * W ^ 6)) ∧
      α / (2 ^ E.ℓ * E.h) ≤ ρ.ex fun C => (unif _).ex fun B => padCorrelation E.noise B (C.1 B) fun σ => C.2 (B, σ) := by
  have h_pos := E.h_pos (α_pos.trans_le decrypts)
  have h_pos' : (0 : ℝ) < E.h := by exact_mod_cast h_pos
  obtain ⟨i, hi, step⟩ : ∃ i ∈ range E.h, 2 * α / E.h ≤ E.hybridBias i - E.hybridBias (i + 1) := by
    refine exists_le_of_sum_le ⟨0, mem_range.2 h_pos⟩ ?_
    rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ h_pos'.ne']
    linarith [E.correlation_eq]
  obtain ⟨v, -, large⟩ := exists_le_of_sum_le univ_nonempty (f := fun _ : Str E.ℓ => 2 * (α / (2 ^ E.ℓ * E.h)))
    (le_trans (le_of_eq (by simp; field_simp)) (step.trans_eq (E.hybridBias_sub ⟨i, mem_range.1 hi⟩)))
  have : 0 < α / (2 ^ E.ℓ * E.h) := by positivity
  rcases F2.eq_zero_or_one (v ⬝ᵥ E.c) with carries | carries <;> simp only [carries, bitSign_zero, bitSign_one] at large
  · linarith
  exact ⟨v, _, carries, by simp [predictor, word, Law.bind_map, Law.bind_pure_comp, -unif_map],
    E.predictor_gates size short pos ⟨i, mem_range.1 hi⟩ v, by linarith⟩

variable {E} {v : Str E.ℓ}

/-- Whoever guesses the pad of one ciphertext guesses the message. -/
theorem Hides.padCorrelation_le (hides : E.Hides T ε) (carries : v ⬝ᵥ E.c = 1) (i : Fin E.h)
    (guess : Words k k × Str (2 * k) × Str k → F2)
    (small : HasCirc (fun x : Words k k × Words E.ℓ k × (Fin E.h → Str k × Str E.ℓ) =>
      v ⬝ᵥ (x.2.2 i).2 + guess (x.1, v ᵥ* x.2.1, (x.2.2 i).1)) T) :
    ((E.word v).ex fun y => (unif _).ex fun B => padCorrelation E.noise B (y B) fun σ => guess (B, y B, σ)) ≤ ε := by
  refine le_trans (Eq.ge ?_) (hides _ small)
  rw [word, Law.ex_map]
  refine E.recipient.ex_congr fun C => (unif _).ex_congr fun B => ((unif F2).ex_congr fun b => ?_).trans (Law.ex_const _ _)
  refine (Law.ex_pi_apply (A := fun _ => Str k × Str E.ℓ) _ i
    fun ct => bitSign (b + (v ⬝ᵥ ct.2 + guess (B, v ᵥ* C.1 B, ct.1)))).trans ?_
  rw [Law.ex_map]
  refine E.noise.ex_congr fun f => congrArg bitSign ?_
  simp only [dotProduct_add, dotProduct_smul, carries, dotProduct_mulVec, smul_eq_mul]
  linear_combination F2.module_add_self b

/-- **An eavesdropper predicts no pad.** -/
theorem Hides.padHidden (hides : E.Hides (6 * ((2 * k) ^ 5 + T)) ε) (carries : v ⬝ᵥ E.c = 1) (short : E.ℓ ≤ 2 * k) (pos : 0 < k)
    (h_pos : 0 < E.h) : PadHidden E.noise (E.word v) T ε :=
  fun guess small => hides.padCorrelation_le carries ⟨0, h_pos⟩ guess (by circuit [small])

/-- A secure scheme seldom makes no error at all. An eavesdropper that sees the syndrome zero bets that the pad is zero. -/
theorem Hides.pow_le (hides : E.Hides (6 * W ^ 5) ε) (size : E.HasSize W) (h_pos : 0 < E.h) : (1 - E.p) ^ (2 * k) / 3 ≤ ε := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 E.c_ne_zero
  obtain ⟨length, sender, -⟩ := size
  have p1 := E.p_le
  have carries : Pi.single j 1 ⬝ᵥ E.c = 1 := by simpa using F2.eq_one_of_ne_zero hj
  have bet (coin : F2) := hides.padCorrelation_le carries ⟨0, h_pos⟩ (fun x => if x.2.2 = 0 then 0 else coin)
    (show HasCirc _ (6 * (W ^ 5 + 0)) by simp only [single_dotProduct, one_mul]; circuit)
  have gain (y f : Str (2 * k)) (B : Words k k) : (if f = 0 then 1 else 0) - (if f ≠ 0 ∧ B *ᵥ f = 0 then 1 else 0) ≤
      (bitSign (y ⬝ᵥ f + if B *ᵥ f = 0 then 0 else 0) + bitSign (y ⬝ᵥ f + if B *ᵥ f = 0 then 0 else 1)) / 2 := by
    by_cases zero : f = 0
    · simp [zero]
    by_cases misled : B *ᵥ f = 0 <;> simp [zero, misled, bitSign_add, neg_le_of_abs_le]
  have zero : E.noise.pr (· = 0) = (1 - E.p) ^ (2 * k) := (mass_bernoulli_eq_pow E.p_nonneg (by linarith) 0).trans (by simp)
  have misled : (E.noise.ex fun f => (unif (Words k k)).pr fun B => f ≠ 0 ∧ B *ᵥ f = 0) ≤ 2 / 3 * (1 - E.p) ^ (2 * k) := by
    refine Law.ex_le_const _ fun f => ?_
    by_cases zero : f = 0
    · simpa [zero] using pow_nonneg (show 0 ≤ 1 - E.p by linarith) _
    have pos : k ≠ 0 := by obtain ⟨i, -⟩ := Function.ne_iff.1 zero; have := i.2; omega
    calc _ = (2 / 3 * (3 / 4) : ℝ) ^ k := by
          simp only [ne_eq, zero, not_false_eq_true, true_and, pr_eq_of_unif (Noise.law_mulVec zero), card_str]
          norm_num [← inv_pow]
      _ ≤ _ := by
          rw [mul_pow, pow_mul]
          exact mul_le_mul (pow_le_of_le_one (by norm_num) (by norm_num) pos) (pow_le_pow_left₀ (by norm_num) (by nlinarith) k)
            (by positivity) (by norm_num)
  have total := (E.word (Pi.single j 1)).ex_mono fun y => E.noise.ex_mono fun f => (unif _).ex_mono fun B => gain (y B) f B
  simp only [Law.ex_sub, Law.ex_div_const, Law.ex_add, Law.ex_const] at total
  simp only [padCorrelation, Law.ex_comm (unif (Words k k))] at bet
  simp only [Law.pr_eq] at zero misled
  linarith [bet 0, bet 1]

end OneBitScheme
end AlekhnovichSize
