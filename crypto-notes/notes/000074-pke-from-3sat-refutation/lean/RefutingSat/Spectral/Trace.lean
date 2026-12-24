import Shared.Probability.Basic

/-!
# The trace method (Lemma 10.4)

Let `X` be a sum of independent sparse matrices of mean zero, with about `Δ` entries in each column. Expand the trace of
`X ^ (2t)` into products. A product has mean zero unless each factor occurs twice, so at most `t` of its factors are
new. Now build the products one factor at a time. The old factors together multiply the total mass by `O(t)`, and the
new ones by `O(Δ)`.
-/

noncomputable section
namespace RefutingSat
open Finset

/-- One coordinate of a uniform function may be drawn again. -/
theorem ex_unif_update {R A : Type} [Finite R] [DecidableEq R] [Finite A] [Nonempty A] (ρ : R) (φ : (R → A) → ℝ) :
    (unif (R → A)).ex φ = (unif (R → A)).ex fun ω => (unif A).ex fun a => φ (Function.update ω ρ a) := by
  rw [unif_fun]
  exact Law.ex_pi_update _ ρ φ

namespace Spectral
variable {R A V : Type} [Fintype V]

/-- The sum of the absolute values of the entries. -/
def mass (M : Matrix V V ℝ) : ℝ := ∑ i, ∑ j, |M i j|

theorem mass_nonneg (M : Matrix V V ℝ) : 0 ≤ mass M := by unfold mass; positivity

theorem abs_trace_le_mass (M : Matrix V V ℝ) : |M.trace| ≤ mass M :=
  (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ =>
    single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem mass_mul_le (Y M : Matrix V V ℝ) : mass (Y * M) ≤ ∑ k, (∑ i, |Y i k|) * ∑ j, |M k j| := by
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp only [Matrix.mul_apply, ← abs_mul]
  exact abs_sum_le_sum_abs _ _

theorem mass_mul_le_of_column {Y : Matrix V V ℝ} {c : ℝ} (column : ∀ k, ∑ i, |Y i k| ≤ c) (M : Matrix V V ℝ) :
    mass (Y * M) ≤ c * mass M := by
  refine (mass_mul_le Y M).trans ?_
  rw [mass, mul_sum]
  gcongr with k
  exact column k

/-- The matrices `Z ρ`, each a function of a uniform sample, have mean zero. A column of one of them has mass at most
`c`, and on average all of them together put mass at most `c Δ` in a column. -/
structure Scattered [Fintype R] [Finite A] [Nonempty A] (Z : R → A → Matrix V V ℝ) (c Δ : ℝ) : Prop where
  centered (ρ : R) (i j : V) : ((unif A).ex fun a => Z ρ a i j) = 0
  column (ρ : R) (a : A) (j : V) : ∑ i, |Z ρ a i j| ≤ c
  total (j : V) : ∑ ρ, (unif A).ex (fun a => ∑ i, |Z ρ a i j|) ≤ c * Δ

theorem sum_words [Fintype R] {M : Type} [AddCommMonoid M] (F : List R → M) (ℓ : ℕ) :
    ∑ w : Fin (ℓ + 1) → R, F (List.ofFn w) = ∑ w : Fin ℓ → R, ∑ ρ, F (ρ :: List.ofFn w) := by
  rw [← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type, sum_comm]
  simp [Fin.consEquiv_apply, List.ofFn_succ]

variable [DecidableEq V] {Z : R → A → Matrix V V ℝ} {c Δ : ℝ}

/-- The product of the matrices with the indices `l`, for the samples `ω`. -/
def chain (Z : R → A → Matrix V V ℝ) (l : List R) (ω : R → A) : Matrix V V ℝ := (l.map fun ρ => Z ρ (ω ρ)).prod

theorem chain_cons (ρ : R) (l : List R) (ω : R → A) : chain Z (ρ :: l) ω = Z ρ (ω ρ) * chain Z l ω := by
  simp [chain]

theorem mass_chain_nil (ω : R → A) : mass (chain Z [] ω) = Fintype.card V := by
  simp [chain, mass, Matrix.one_apply, apply_ite abs]

theorem chain_update [DecidableEq R] {ρ : R} {l : List R} (new : ρ ∉ l) (ω : R → A) (a : A) :
    chain Z l (Function.update ω ρ a) = chain Z l ω :=
  congrArg List.prod <| List.map_congr_left fun σ mem => by
    rw [Function.update_of_ne fun e : σ = ρ => new (e ▸ mem)]

variable [Fintype R]

theorem sum_pow_eq (ω : R → A) (ℓ : ℕ) : (∑ ρ, Z ρ (ω ρ)) ^ ℓ = ∑ w : Fin ℓ → R, chain Z (List.ofFn w) ω := by
  induction ℓ with
  | zero => simp [chain]
  | succ ℓ ih =>
    rw [sum_words (chain Z · ω), pow_succ', ih, sum_mul_sum, sum_comm]
    simp only [chain_cons]

namespace Scattered
variable [Finite A] [Nonempty A] (h : Scattered Z c Δ)
include h

theorem mass_chain_le (nonneg : 0 ≤ c) (l : List R) (ω : R → A) :
    mass (chain Z l ω) ≤ c ^ l.length * Fintype.card V := by
  induction l with
  | nil => simp [mass_chain_nil]
  | cons ρ l ih =>
    rw [chain_cons, List.length_cons, pow_succ', mul_assoc]
    exact (mass_mul_le_of_column (h.column _ _) _).trans (mul_le_mul_of_nonneg_left ih nonneg)

variable [DecidableEq R]

/-- A factor that occurs only once makes the mean vanish. -/
theorem ex_chain_eq_zero {ρ : R} {l : List R} (once : l.count ρ = 1) (ω : R → A) (i j : V) :
    ((unif A).ex fun a => chain Z l (Function.update ω ρ a) i j) = 0 := by
  induction l generalizing i with
  | nil => simp at once
  | cons σ l ih =>
    simp only [chain_cons, Matrix.mul_apply, Law.ex_sum]
    refine sum_eq_zero fun k _ => ?_
    by_cases e : σ = ρ
    · subst e
      have new : σ ∉ l := by simpa [List.count_eq_zero] using once
      simp only [chain_update new, Function.update_self, Law.ex_mul_const, h.centered, zero_mul]
    · simp only [Function.update_of_ne e, Law.ex_const_mul, ih (by rwa [List.count_cons_of_ne e] at once), mul_zero]

/-- The mean mass of a product, divided by `Δ` for each distinct factor. -/
def _root_.RefutingSat.Spectral.discounted (Z : R → A → Matrix V V ℝ) (Δ : ℝ) (l : List R) : ℝ :=
  ((unif (R → A)).ex fun ω => mass (chain Z l ω)) / Δ ^ l.toFinset.card

omit h in
theorem _root_.RefutingSat.Spectral.discounted_nonneg (pos : 0 < Δ) (l : List R) : 0 ≤ discounted Z Δ l :=
  div_nonneg (Law.ex_nonneg _ _ fun _ => mass_nonneg _) (pow_pos pos _).le

/-- The next factor is one of the old ones or is new. All new ones together count as much as one old one. -/
theorem sum_discounted_cons_le (nonneg : 0 ≤ c) (pos : 0 < Δ) (l : List R) :
    ∑ ρ, discounted Z Δ (ρ :: l) ≤ c * (l.length + 1) * discounted Z Δ l := by
  let load (ρ k) := (unif A).ex fun a => ∑ i, |Z ρ a i k|
  let row (k) := (unif (R → A)).ex fun ω => ∑ j, |chain Z l ω k j|
  have load_nonneg (ρ k) : 0 ≤ load ρ k := Law.ex_nonneg _ _ fun _ => sum_nonneg fun _ _ => abs_nonneg _
  have row_nonneg (k) : 0 ≤ row k := Law.ex_nonneg _ _ fun _ => sum_nonneg fun _ _ => abs_nonneg _
  have old (ρ) (mem : ρ ∈ l.toFinset) : discounted Z Δ (ρ :: l) ≤ c * discounted Z Δ l := by
    simp only [discounted, List.toFinset_cons, insert_eq_of_mem mem, chain_cons]
    rw [← mul_div_assoc, ← Law.ex_const_mul]
    exact div_le_div_of_nonneg_right (Law.ex_mono _ fun ω => mass_mul_le_of_column (h.column _ _) _) (pow_pos pos _).le
  have new (ρ) (mem : ρ ∈ l.toFinsetᶜ) :
      discounted Z Δ (ρ :: l) ≤ (∑ k, load ρ k * row k) / Δ ^ (l.toFinset.card + 1) := by
    rw [mem_compl] at mem
    rw [discounted, List.toFinset_cons, card_insert_of_notMem mem, ex_unif_update ρ]
    simp only [chain_cons, chain_update (mt List.mem_toFinset.2 mem), Function.update_self]
    refine div_le_div_of_nonneg_right ((Law.ex_mono _ fun ω => Law.ex_mono _ fun a => mass_mul_le _ _).trans_eq ?_)
      (pow_pos pos _).le
    simp only [load, row, Law.ex_sum, Law.ex_mul_const, Law.ex_const_mul]
  have all_new : ∑ ρ, ∑ k, load ρ k * row k ≤ c * Δ * (unif (R → A)).ex fun ω => mass (chain Z l ω) := by
    unfold mass
    rw [sum_comm, Law.ex_sum, mul_sum]
    exact sum_le_sum fun k _ => (sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right (h.total k) (row_nonneg k))
  rw [← sum_add_sum_compl l.toFinset,
    show c * (l.length + 1) * discounted Z Δ l = l.length * (c * discounted Z Δ l) + c * discounted Z Δ l by ring]
  refine add_le_add ((sum_le_card_nsmul _ _ _ old).trans ?_) ((sum_le_sum new).trans ?_)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (List.toFinset_card_le _))
      (mul_nonneg nonneg (discounted_nonneg pos l))
  · rw [← sum_div]
    refine (div_le_div_of_nonneg_right ((sum_le_univ_sum_of_nonneg fun ρ =>
      sum_nonneg fun k _ => mul_nonneg (load_nonneg ρ k) (row_nonneg k)).trans all_new) (pow_pos pos _).le).trans_eq ?_
    rw [discounted, pow_succ]
    field_simp

theorem sum_discounted_le (nonneg : 0 ≤ c) (pos : 0 < Δ) {ℓ L : ℕ} (short : ℓ ≤ L) :
    ∑ w : Fin ℓ → R, discounted Z Δ (List.ofFn w) ≤ (c * L) ^ ℓ * Fintype.card V := by
  induction ℓ with
  | zero => simp [discounted, mass_chain_nil]
  | succ ℓ ih =>
    rw [sum_words, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun w _ => (h.sum_discounted_cons_le nonneg pos _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ nonneg) (discounted_nonneg pos _))
    rw [List.length_ofFn]
    exact_mod_cast short

/-- A product of `2t` factors contributes only if at most `t` of them are distinct. -/
theorem ex_trace_chain_le (one : 1 ≤ Δ) {t : ℕ} {l : List R} (length : l.length = 2 * t) :
    ((unif (R → A)).ex fun ω => (chain Z l ω).trace) ≤ Δ ^ t * discounted Z Δ l := by
  have pos : 0 < Δ := by linarith
  by_cases once : ∃ ρ, l.count ρ = 1
  · obtain ⟨ρ, once⟩ := once
    rw [ex_unif_update ρ]
    simp only [Matrix.trace, Matrix.diag, Law.ex_sum, h.ex_chain_eq_zero once, Law.ex_const, sum_const_zero]
    exact mul_nonneg (pow_pos pos _).le (discounted_nonneg pos l)
  · have twice := card_nsmul_le_sum l.toFinset (l.count ·) 2 fun ρ mem => by
      have := List.count_pos_iff.2 (List.mem_toFinset.1 mem)
      have := not_exists.1 once ρ
      omega
    rw [List.sum_toFinset_count_eq_length, smul_eq_mul] at twice
    calc _ ≤ Δ ^ l.toFinset.card * discounted Z Δ l := by
          rw [discounted, mul_div_cancel₀ _ (pow_pos pos _).ne']
          exact Law.ex_mono _ fun ω => (le_abs_self _).trans (abs_trace_le_mass _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by omega)) (discounted_nonneg pos l)

/-- **The trace method.** -/
theorem ex_trace_pow_le (nonneg : 0 ≤ c) (one : 1 ≤ Δ) (t : ℕ) :
    ((unif (R → A)).ex fun ω => ((∑ ρ, Z ρ (ω ρ)) ^ (2 * t)).trace) ≤ ((2 * t * c) ^ 2 * Δ) ^ t * Fintype.card V := by
  have pos : 0 < Δ := by linarith
  simp only [sum_pow_eq, Matrix.trace_sum, Law.ex_sum]
  refine (sum_le_sum fun w _ => h.ex_trace_chain_le one List.length_ofFn).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h.sum_discounted_le nonneg pos le_rfl) (pow_pos pos _).le).trans_eq ?_
  rw [pow_mul, ← mul_assoc, ← mul_pow]
  congr 2
  push_cast
  ring

end Scattered
end Spectral
end RefutingSat
