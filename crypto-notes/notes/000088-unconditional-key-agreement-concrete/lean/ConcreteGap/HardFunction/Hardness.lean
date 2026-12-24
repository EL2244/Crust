import ConcreteGap.HardFunction.InFields
import ConcreteGap.HardFunction.Chain
import Shared.Probability.Fourier.Binary
import Shared.Complexity.Circuit.Boolean

/-!
# Circuits that take 64 turns cannot guess the hard function

Evaluating a polynomial is linear in its coefficients, and a nonzero polynomial has few roots. So the hard function is a
chain of linear look-ups.
-/

noncomputable section
namespace ConcreteGap.HardFunction
open Complexity Finset Modulus
open Polynomial hiding cyclotomic

theorem evaluate_add (P : Modulus) (n : ℕ) (t t' : ℕ → F2) (ξ : P.Residue) :
    evaluate P n (t + t') ξ = evaluate P n t ξ + evaluate P n t' ξ := by
  simp only [evaluate, skip_add, ofBits_add, add_mul, sum_add_distrib]

/-- A nonzero string gives a nonzero polynomial, which has few roots. -/
theorem pr_evaluate_eq_zero {P : Modulus} (field : P.IsField) {n : ℕ} {t : Fin n → F2} (nonzero : t ≠ 0) :
    (unif P.Residue).pr (evaluate P n (pad t) · = 0) ≤ n / Fintype.card P.Residue := by
  classical
  have : Fact (Irreducible P.poly) := ⟨field⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ i ∈ range n, monomial i (P.ofBits (skip (i * P.degree) (pad t))) := ⟨_, rfl⟩
  have ne : p ≠ 0 := fun zero => nonzero <| funext fun j => by
    have : P.ofBits (skip (j / P.degree * P.degree) (pad t)) = 0 := by
      simpa [hp, finsetSum_coeff, coeff_monomial, (Nat.div_le_self _ P.degree).trans_lt j.2] using
        congrArg (coeff · (j / P.degree)) zero
    simpa [skip, Nat.div_add_mod'] using P.ofBits_eq_iff.1 this _ (Nat.mod_lt j field.degree_pos)
  rw [pr_unif]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_le_natDegree_of_eval_eq_zero ne fun ξ mem => ?_).trans ?_))
    (by positivity)
  · simpa [hp, evaluate, eval_finsetSum] using (mem_filter.1 mem).2
  · exact hp ▸ natDegree_sum_le_of_forall_le _ _ fun i mem => (natDegree_monomial_le _).trans (mem_range.1 mem).le

/-- The hard function as a chain. -/
def chain (d n : ℕ) : LinearChain (Fin (2 * (3 * d)) → F2) (Fin n) (cyclotomic (3 * d)).Residue where
  start := (cyclotomic (3 * d)).bitsEquiv
  look ξ := .mk' (fun t => evaluate _ n (pad t) ξ) fun t t' => by simp only [pad_add, evaluate_add]
  last u := .mk' (fun t => lastBit d n (pad t) ((cyclotomic (3 * d)).toBits u)) fun t t' => by
    simp only [lastBit, pad_add, evaluate_add, toBits_add, add_mul, sum_add_distrib]

theorem address_chain (d n : ℕ) (σ t) (k : ℕ) :
    (chain d n).address σ t k = (evaluate (cyclotomic (3 * d)) n (pad t))^[k] ((cyclotomic (3 * d)).ofBits (pad σ)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- A uniform element of a large field begins with a uniform element of a small one, and an independent uniform string. -/
theorem law_two_parts {P Q : Modulus} (room : 2 * P.degree ≤ Q.degree) :
    (law fun u : Q.Residue => (P.ofBits (Q.toBits u), fun i : Fin P.degree => Q.toBits u (P.degree + i))) = unif _ := by
  refine law_of_surjective (.mk' (fun u : Q.Residue => (P.ofBits (Q.toBits u), fun i : Fin P.degree => Q.toBits u (P.degree + i)))
    fun u v => ?_) fun c => ?_
  · rw [show Q.toBits (u + v) = Q.toBits u + Q.toBits v from funext (Q.toBits_add u v), ofBits_add]
    rfl
  · refine ⟨Q.ofBits fun i => if i < P.degree then P.toBits c.1 i else pad c.2 (i - P.degree), ?_⟩
    change (P.ofBits _, _) = (c.1, c.2)
    refine congrArg₂ Prod.mk (P.ofBits_eq_iff.2 fun i hi => ?_) (funext fun i => ?_)
    · rw [toBits_ofBits, ite_eq_left (by omega), ite_eq_left hi]
    · rw [toBits_ofBits, ite_eq_left (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, pad_val]

/-- A random parity of the value at a random point is unbiased, unless the point is a root. -/
theorem ex_bitSign_parity {P Q : Modulus} (field : P.IsField) (room : 2 * P.degree ≤ Q.degree) {n : ℕ} {t : Fin n → F2}
    (nonzero : t ≠ 0) :
    (unif Q.Residue).ex (fun u => bitSign (∑ i ∈ range P.degree,
      P.toBits (evaluate P n (pad t) (P.ofBits (Q.toBits u))) i * Q.toBits u (P.degree + i))) ≤ n / 2 ^ P.degree := by
  classical
  have parity (a : P.Residue) : (unif (Fin P.degree → F2)).ex (fun ρ => bitSign ((fun i : Fin P.degree => P.toBits a i) ⬝ᵥ ρ)) =
      if a = 0 then 1 else 0 := by
    rw [Cube.ex_bitSign_dotProduct]
    by_cases zero : a = 0
    · rw [ite_eq_left zero, ite_eq_left (_root_.funext fun i => zero ▸ P.toBits_zero i)]
    · rw [ite_eq_right zero, ite_eq_right fun h => zero (P.ext_toBits fun i hi => (congrFun h ⟨i, hi⟩).trans (P.toBits_zero i).symm)]
  have split := ex_unif_comp (law_two_parts room) fun c =>
    bitSign ((fun i : Fin P.degree => P.toBits (evaluate P n (pad t) c.1) i) ⬝ᵥ c.2)
  rw [ex_unif_pair] at split
  simp only [parity] at split
  have roots := pr_evaluate_eq_zero field nonzero
  rw [Law.pr_eq, ← split, card_residue] at roots
  simpa only [sum_range, dotProduct, Nat.cast_pow, Nat.cast_ofNat] using roots

theorem ex_bitSign_last {d n : ℕ} (field : (cyclotomic d).IsField) {t : Fin n → F2} (nonzero : t ≠ 0) :
    (unif (cyclotomic (3 * d)).Residue).ex (fun u => bitSign ((chain d n).last u t)) ≤ n / 2 ^ (2 * d) :=
  ex_bitSign_parity (Q := cyclotomic (3 * d)) field (show 2 * (2 * d) ≤ 2 * (3 * d) by omega) nonzero

/-- On a seed followed by a string, the hard function gives the bit at the end of the chain. -/
theorem chainBit_append (k d n : ℕ) (σ : Fin (2 * (3 * d)) → F2) (t : Fin n → F2) :
    chainBit k d n (pad (Fin.append σ t)) = (chain d n).last ((chain d n).address σ t k) t := by
  have rest : skip (6 * d) (pad (Fin.append σ t)) = pad t := funext fun i => by
    rw [skip, show 6 * d = 2 * (3 * d) by omega]
    rcases lt_or_ge i n with h | h
    · exact (pad_of_lt _ (by omega)).trans ((Fin.append_right σ t ⟨i, h⟩).trans (pad_of_lt t h).symm)
    · rw [pad_of_le _ (by omega), pad_of_le _ h]
  have seed : (cyclotomic (3 * d)).ofBits (pad (Fin.append σ t)) = (cyclotomic (3 * d)).ofBits (pad σ) :=
    (ofBits_inj _).2 fun i (h : i < 2 * (3 * d)) =>
      (pad_of_lt _ (by omega)).trans ((Fin.append_left σ t ⟨i, h⟩).trans (pad_of_lt σ h).symm)
  rw [chainBit, rest, seed, address_chain]
  rfl

/-- The addresses are long enough to lose `log n + 50` bits in each turn. -/
theorem long_enough {h n k : ℕ} (large : 13 ≤ h) (short : n < 9 ^ (h + 1)) (few : k ≤ 63) :
    (n + 1) ^ (k + 1) * (2 ^ 50) ^ (k + 3) ≤ 2 ^ (2 * 3 ^ h) := by
  have linear : 2000 * h ≤ 3 ^ h := by
    clear short
    induction h, large using Nat.le_induction with
    | base => norm_num
    | succ h _ ih => omega
  have length : n + 1 ≤ 2 ^ (4 * (h + 1)) := by rw [pow_mul]; exact le_trans short (Nat.pow_le_pow_left (by norm_num) _)
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left length _)).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right Nat.two_pos (by nlinarith)

/-- **A circuit that takes turns cannot guess the bit at the end of the chain.** -/
theorem pr_chainBit_le {h n k S : ℕ} {δ E : ℕ → ℝ} (large : 13 ≤ h) (short : n < 9 ^ (h + 1)) (few : k ≤ 63)
    (turns : SmallCircuitsTakeTurns S (2 * (3 * 3 ^ h)) n (k + 1) δ E) (entropy : ∀ j < k + 1, δ j = 0 ∧ 384 * 3 ^ h + 50 ≤ E j)
    {A : (Fin (2 * (3 * 3 ^ h) + n) → F2) → F2} (circuit : HasCirc A S) :
    (unif _).pr (fun x => A x = chainBit k (3 ^ h) n (pad x)) ≤ 1 / 2 + 1 / 2 ^ 40 := by
  have long := long_enough large short few
  have field := isField_cyclotomic h
  have field' := isField_cyclotomic (h + 1)
  rw [pow_succ'] at field'
  replace entropy : ∀ j < k + 1, δ j = 0 ∧ ((384 * 3 ^ h + 50 : ℕ) : ℝ) ≤ E j := by exact_mod_cast entropy
  generalize 3 ^ h = d at A circuit turns entropy long field field'
  obtain ⟨I, g, hidden, gifts⟩ := turns (Fin (2 * (3 * d))) (Fin n) Unit (Fintype.card_fin _) (Fintype.card_fin _)
    (fun x => A (Fin.append x.1 x.2.1)) (circuit.comp_proj (.append (by fun_prop) (by fun_prop)))
  obtain ⟨gift, takesTurns⟩ := gifts 0
  have card : (Fintype.card (cyclotomic (3 * d)).Residue : ℝ) = 2 ^ (2 * (3 * d)) := by rw [card_residue]; exact Nat.cast_pow 2 _
  have guess := (chain d n).pr_guess_le (D := n) (ε := 1 / 2 ^ 50) (η := n / 2 ^ (2 * d)) takesTurns n.cast_nonneg (by positivity)
    (by positivity) (fun _ => pr_evaluate_eq_zero field') (fun _ => ex_bitSign_last field) (fun j lt => ?_) ?_
  · have : (k : ℝ) ≤ 63 := by exact_mod_cast few
    rw [← pr_unif_equiv (Fin.appendEquiv _ _)]
    exact (Law.pr_mono _ fun ω right => right.trans (chainBit_append k d n ω.1 ω.2)).trans (guess.trans (by linarith))
  · have spent : ((2 * (3 * d) * (j + 1) + 50 : ℕ) : ℝ) ≤ (384 * d + 50 : ℕ) := Nat.cast_le.2 (by nlinarith)
    have enough := hidden j lt
    rw [(entropy j lt).1] at enough
    have := Real.rpow_le_rpow_of_exponent_le one_le_two
      (show ((2 * (3 * d) * (j + 1) + 50 : ℕ) : ℝ) + g j ≤ (#(I j) : ℕ) by linarith [(entropy j lt).2])
    rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_natCast, pow_add, pow_mul _ (2 * (3 * d))] at this
    rw [card]
    linarith
  · have smaller : (1 / 2 ^ (2 * (3 * d)) : ℝ) ≤ 1 / 2 ^ (2 * d) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    replace long : ((n + 1) ^ (k + 1) * (2 ^ 50) ^ (k + 3) : ℝ) ≤ 2 ^ (2 * d) := by exact_mod_cast long
    have B0 : (0 : ℝ) < 2 ^ 50 := by positivity
    generalize (2 : ℝ) ^ 50 = B at B0 long
    calc (n / 2 ^ (2 * d) + 1 / Fintype.card (cyclotomic (3 * d)).Residue) / (1 / B) ^ 2
        ≤ (n + 1) / 2 ^ (2 * d) / (1 / B) ^ 2 := by rw [card, add_div (n : ℝ)]; gcongr (_ + ?_) / _
      _ ≤ (n + 1) / ((n + 1) ^ (k + 1) * B ^ (k + 3)) / (1 / B) ^ 2 := by gcongr _ / ?_ / _
      _ = 1 / B * (1 / B / (n + 1)) ^ k := by simp only [div_pow, one_pow, pow_add]; field_simp

end ConcreteGap.HardFunction
