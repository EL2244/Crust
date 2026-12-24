import EKEX.Geometry.Containment
import Shared.Probability.Concentration.WithoutReplacement

/-! # One tail bound, and the weights of a random code

Every probability that the pass has to keep small is the upper tail of a count that is no more spread out than a binomial one. -/

noncomputable section
namespace EkexMemory
open EKEX Geometry Finset
variable {α κ Ω : Type} {μ : Law α} {l k : ℕ} {b K : ℚ}

/-- Chernoff's bound shows that `l` trials of probability `b` have `k` successes with probability at most `1 / K`. The large powers are
compared as whole numbers. -/
def tailFits (l k : ℕ) (b K : ℚ) : Bool :=
  let z := k * (1 - b) / (b * (l - k))
  let a := 1 + b * (z - 1)
  decide (0 ≤ b ∧ b ≤ 1 ∧ 1 ≤ z ∧ 0 < K) &&
    Nat.ble (K.num.natAbs * a.num.natAbs ^ l * z.den ^ k) (z.num.natAbs ^ k * (K.den * a.den ^ l))

/-- The exponential moments of `X` are at most those of `l` trials of probability `b`. -/
def Dominated (μ : Law α) (X : α → ℕ) (l : ℕ) (b : ℝ) : Prop := ∀ z : ℝ, 1 ≤ z → μ.ex (z ^ X ·) ≤ (1 + b * (z - 1)) ^ l

theorem tailFits_range (h : tailFits l k b K) : 0 ≤ (b : ℝ) ∧ (b : ℝ) ≤ 1 ∧ 0 < (K : ℝ) := by
  obtain ⟨b0, b1, -, K0⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 h).1
  exact ⟨mod_cast b0, mod_cast b1, mod_cast K0⟩

theorem Dominated.tail {X : α → ℕ} (h : Dominated μ X l b) (fits : tailFits l k b K) : μ.pr (k ≤ X ·) ≤ 1 / K := by
  simp only [tailFits, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at fits
  generalize k * (1 - b) / (b * (l - k)) = z at fits
  obtain ⟨⟨b0, -, z1, K0⟩, fits⟩ := fits
  have whole {x : ℚ} (h : 0 ≤ x) : (x.num.natAbs : ℝ) = x * x.den := by
    rw [Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 h)]
    exact_mod_cast x.mul_den_eq_num.symm
  have fits := (Nat.cast_le (α := ℝ)).2 fits
  simp only [Nat.cast_mul, Nat.cast_pow, whole K0.le, whole (zero_le_one.trans z1),
    whole (add_nonneg zero_le_one (mul_nonneg b0 (sub_nonneg.2 z1))), mul_pow] at fits
  have z1 : (1 : ℝ) ≤ z := mod_cast z1
  have den (x : ℚ) : (0 : ℝ) < x.den := mod_cast x.den_pos
  have power : K * ((1 + b * (z - 1) : ℚ) : ℝ) ^ l ≤ z ^ k :=
    le_of_mul_le_mul_right (by linarith) (mul_pos (mul_pos (den K) (pow_pos (den (1 + b * (z - 1))) l)) (pow_pos (den z) k))
  have pos : (0 : ℝ) < z ^ k := by positivity
  refine (μ.pr_mono fun a le => pow_le_pow_right₀ z1 le).trans ((μ.pr_ge_le (fun _ => by positivity) pos).trans ?_)
  rw [div_le_div_iff₀ pos (mod_cast K0), one_mul, mul_comm]
  exact le_trans (by push_cast; exact mul_le_mul_of_nonneg_left (h z z1) (mod_cast K0.le)) power

theorem ex_pow_count [Fintype κ] (μ : κ → Law α) (E : κ → α → Prop) [∀ i, DecidablePred (E i)] (B : Finset κ) (z : ℝ) :
    ((Law.pi μ).ex fun x => z ^ #{i ∈ B | E i (x i)}) = ∏ i ∈ B, (1 + (μ i).pr (E i) * (z - 1)) := by
  simp only [← prod_const, prod_filter]
  rw [Law.ex_pi_prod_finset μ B fun i a => if E i a then z else 1]
  exact prod_congr rfl fun i _ => by rw [Law.ex_ite]; ring

theorem dominated_iid [Fintype κ] (E : α → Prop) [DecidablePred E] (B : Finset κ) :
    Dominated (μ.iid κ) (fun x => #{i ∈ B | E (x i)}) #B (μ.pr E) :=
  fun z _ => ((ex_pow_count _ (fun _ => E) B z).trans (prod_const _)).le

/-- Sampling without replacement. -/
theorem ex_prod_sample_le [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {w : Ω → ℝ} {b z : ℝ} (nonneg : ∀ o, 0 ≤ w o) (mean : (unif Ω).ex w ≤ b)
    (z1 : 1 ≤ z) (B : Finset Ω) : ((unif (Equiv.Perm Ω)).ex fun σ => ∏ o ∈ B, (1 + w (σ o) * (z - 1))) ≤ (1 + b * (z - 1)) ^ #B := by
  have pos o : 0 < 1 + w o * (z - 1) := by linarith [mul_nonneg (nonneg o) (sub_nonneg.2 z1)]
  have := ex_perm_exp_le (S := B) fun o => Real.log (1 + w o * (z - 1))
  simp only [Real.exp_sum, Real.exp_log (pos _)] at this
  refine this.trans (pow_le_pow_left₀ (Law.ex_nonneg _ _ fun o => (pos o).le) ?_ _)
  rw [Law.ex_add, Law.ex_const, Law.ex_mul_const]
  linarith [mul_le_mul_of_nonneg_right mean (sub_nonneg.2 z1)]

/-! ## The weights of a random code -/

variable {p H : ℕ} [Modulus p] {I : Type} [Coordinates I] {B : Finset I} {Y : Code p I}

/-- A nonzero codeword has fewer than `k` zeros in `B`. -/
def FewZeros (Y : Code p I) (B : Finset I) (k : ℕ) : Prop := ∀ v ∈ Y, k ≤ #{i ∈ B | v i = 0} → v = 0

theorem FewZeros.eq_zero (h : FewZeros Y B k) {v : I → ZMod p} (mem : v ∈ Y) (except : Finset I) (few : k + #except ≤ #B)
    (zero : ∀ i ∈ B, i ∉ except → v i = 0) : v = 0 := h v mem <| by
  have := (card_le_card (s := B) (t := {i ∈ B | v i = 0} ∪ except) fun i hi => by
    by_cases e : i ∈ except <;> simp [e, hi, zero]).trans (card_union_le _ _)
  omega

theorem FewZeros.restrict {π : Equiv.Perm I} (h : FewZeros Y (B.map π.toEmbedding) k) : FewZeros (Y.restrict π) B k := by
  rintro _ ⟨v, mem, rfl⟩ many
  rw [h v mem (by rw [card_filter, sum_map]; rwa [card_filter] at many), map_zero]

/-- The first moment. -/
theorem pr_many_zeros {X : α → Code p I} {q : ℝ} (q0 : 0 ≤ q) (each : ∀ v ≠ 0, μ.pr (v ∈ X ·) ≤ q / p ^ Fintype.card I)
    (fits : tailFits #B k (1 / p) K) : (μ.pr fun a => ¬FewZeros (X a) B k) ≤ q / K := by
  have count := dominated_iid (μ := unif (ZMod p)) (· = 0) B
  rw [← unif_fun, pr_unif_eq, ZMod.card, show (1 / p : ℝ) = (1 / p : ℚ) by simp] at count
  have tail := count.tail fits
  rw [pr_unif, Fintype.card_fun, ZMod.card, Nat.cast_pow] at tail
  calc _ ≤ μ.pr fun a => ∃ v ∈ univ.filter fun v : I → ZMod p => k ≤ #{i ∈ B | v i = 0}, v ≠ 0 ∧ v ∈ X a :=
        μ.pr_mono fun a h => by_contra fun none => h fun v mem many => by_contra fun ne => none ⟨v, by simpa using many, ne, mem⟩
    _ ≤ ∑ v ∈ univ.filter fun v : I → ZMod p => k ≤ #{i ∈ B | v i = 0}, q / p ^ Fintype.card I :=
        (μ.pr_exists_mem_le _ _).trans <| sum_le_sum fun v _ => by
          by_cases zero : v = 0
          · rw [μ.pr_eq_zero fun _ h => h.1 zero]; positivity
          · exact (μ.pr_mono fun _ h => h.2).trans (each v zero)
    _ ≤ q / K := by
        rw [sum_const, nsmul_eq_mul, mul_div_left_comm, ← mul_one_div q]
        exact mul_le_mul_of_nonneg_left tail q0

theorem pr_not_fewZeros {M : ℕ} (even : 2 * H ≤ Fintype.card I) (long : 130 ≤ Fintype.card I)
    (fits : tailFits #B k (1 / p) (2 * p ^ (H + 1) * M : ℕ)) : ((randomCode p I H).pr fun Y => ¬FewZeros Y B k) ≤ 1 / M := by
  have := p_pos (p := p)
  refine (pr_many_zeros (X := id) (q := 2 * p ^ (H + 1)) (by positivity) (fun v ne => (pr_mem_randomCode even long ne).trans ?_) fits).trans_eq ?_
  · rw [mul_div_assoc]; gcongr; norm_num
  · push_cast; rw [← div_div, div_self (by positivity)]

theorem pr_not_fewZeros_dual {M : ℕ} (even : 2 * H ≤ Fintype.card I) (long : 130 ≤ Fintype.card I)
    (fits : tailFits #B k (1 / p) (2 * p ^ (Fintype.card I - H + 1) * M : ℕ)) :
    ((randomCode p I H).pr fun Y => ¬FewZeros Y.dual B k) ≤ 1 / M := by
  have := p_pos (p := p)
  refine (pr_many_zeros (q := 2 * p ^ (Fintype.card I - H + 1)) (by positivity)
    (fun v ne => (pr_mem_dual_randomCode even long ne).trans ?_) fits).trans_eq ?_
  · rw [mul_div_assoc]
    refine mul_le_mul (by norm_num) ?_ (by positivity) (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_succ', ← pow_add]
    exact p_pow_le (by omega)
  · push_cast; rw [← div_div, div_self (by positivity)]

end EkexMemory
