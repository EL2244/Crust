import Superlinear.Oracles.Pooling
import Superlinear.Oracles.Selection
import Superlinear.Oracles.Correction

/-! # One compaction step (Lemma 19.1)

Let the cheap kernel `R` be close to `F`. Write each call of `F` as `R + (F - R)`, and expand the product over the
calls. The terms with many differences are tiny, so their coefficients do not matter. The other terms call `F` only a
few times, and a signed selection sends these calls to a shorter list of slots. In this way the calls of `F` are
replaced by as many calls of `R`, and by fewer calls of `F`.

The paper switches a copy of `R` off when its call has gone to a slot. We treat the simulation of `R` as a black box,
and run such a copy on the trivial pair, where it has some value `ρ` near 1. So we expand `ρ F` in place of `F`, and
divide by a power of `ρ` at the end. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {α β Λ Slot : Type} [Fintype Λ] [Fintype Slot] {F R : α → β → ℝ} {t size s s' e E : ℕ} {ε η : ℝ}

/-- The kernel `F` is fit to be an oracle, and `R` approximates it to `e` bits. -/
structure NearOracle (R F : α → β → ℝ) (e : ℕ) : Prop where
  norm : NormLE F 1
  accepts : ∃ x y, F x y = 1
  close : NormLE (fun x y => R x y - F x y) (1 / 2 ^ e)

theorem NearOracle.norm_le_two (h : NearOracle R F e) : NormLE R 2 :=
  ((h.close.add h.norm).congr fun x y => by ring).mono (by linarith [half_pow_le_one e])

/-- `R` is also close to `ρ F`, if `ρ` is close to 1. -/
theorem NearOracle.close_to_multiple (h : NearOracle R F e) {ρ : ℝ} (near : |ρ - 1| ≤ 1 / 2 ^ e) :
    NormLE (fun x y => ρ * F x y - R x y) (2 * (1 / 2 ^ e)) := by
  have scaling := h.norm.smul (fun _ _ => near) (by positivity)
  have difference := h.close.smul (w := fun _ _ => -1) (by simp) zero_le_one
  exact ((scaling.add difference).congr fun x y => by ring).mono (by linarith)

/-! ## The new signed sum

`ΦR` simulates a call of `R` for each of the given calls `Λ`, and `ΦF` a call of `F` for each slot. The trivial pair is
called `idle`. -/

namespace Compacted
variable (S : Selection Λ Slot t size)

/-- The guessed bits: a flag for each call, a selection for the flagged calls, and a mode for each call. A flag stands
for the difference `F - R`, and the mode picks its term `F`. -/
abbrev Choice : Type := (Λ → Bool) × S.Guess × (Λ → Bool)

/-- The sign of the selection, times -1 for each difference whose term `R` is picked. -/
def weight (g : Choice S) : ℝ := S.sign (g.1, g.2.1) * correction g.1 g.2.2

/-- The calls whose mode is set go to the slots, and the others to their copies of `R`. -/
def term (ΦR : (Λ → α × β) → ℝ) (ΦF : (Slot → α × β) → ℝ) (idle : α × β) (g : Choice S) (q : Λ → α × β) : ℝ :=
  (ΦR fun l => if g.2.2 l then idle else q l) *
    ΦF fun r => (S.source g.2.1 r).elim idle fun l => if g.2.2 l then q l else idle

/-- What a term is meant to be: `F` at the calls whose mode is set, and `R` at the others. -/
def mixed (F R : α → β → ℝ) (mode : Λ → Bool) (q : Λ → α × β) : ℝ :=
  ∏ l, if mode l then F (q l).1 (q l).2 else R (q l).1 (q l).2

theorem abs_weight_le (g : Choice S) : |weight S g| ≤ 1 :=
  (abs_mul _ _).trans_le (mul_le_one₀ (S.abs_sign _) (abs_nonneg _) (abs_correction_le _ _))

variable [DecidableEq Λ] {ΦR : (Λ → α × β) → ℝ} {ΦF : (Slot → α × β) → ℝ}

/-- Apart from the two simulations, the sum has a constant number of gates for each bit of the calls. -/
theorem isSignedSum [Strings α] [Strings β] (items : Fintype.card Λ ≤ size) (cheapR : IsSignedSum ΦR s)
    (cheapF : IsSignedSum ΦF s') (idle : α × β) :
    IsSignedSum (fun q => ∑ g, weight S g * term S ΦR ΦF idle g q) (s + s' + 12 * size * (len α + len β + 1) + 6) := by
  have kept : HasCirc (fun (p : (Λ → α × β) × Choice S) l => if p.2.2.2 l then idle else p.1 l)
    (Fintype.card Λ * (3 * (len α + len β))) := by gates
  have sent : HasCirc (fun p : (Λ → α × β) × Choice S => (p.2.2.1, fun l => if p.2.2.2 l then p.1 l else idle))
    (Fintype.card Λ * (3 * (len α + len β))) := by gates
  have flags : HasCirc (fun p : (Λ → α × β) × Choice S => (p.2.1, p.2.2.1)) 0 := by gates
  have modes : HasCirc (fun p : (Λ → α × β) × Choice S => (p.2.1, p.2.2.2)) 0 := by gates
  have weights := (S.sign_cheap.comp flags).mul (isSignedSum_correction.comp modes)
  have terms := (cheapR.comp kept).mul (cheapF.comp ((S.gather idle).comp sent))
  refine (weights.mul terms).sum.mono ?_
  lengths
  linarith [S.short, Nat.mul_le_mul_right (len α + len β) items, Nat.zero_le (size * (len α + len β))]

/-! ## Its two errors -/

/-- **The error of the expansion** (Step 4 in the paper). Only the terms with more than `t` differences have a wrong
coefficient, and each difference brings a small factor `η`. -/
theorem expansion_error (items : Fintype.card Λ ≤ size) (hR : NormLE R 2)
    (close : NormLE (fun x y => F x y - R x y) (2 * η)) (η0 : 0 < η) (η1 : η ≤ 1) :
    Mixture univ (fun q => ∑ g, weight S g * mixed F R g.2.2 q - ∏ l, F (q l).1 (q l).2)
      (2 * 2 ^ (3 * size) * η ^ t) := by
  have many : (2 : ℝ) ^ Fintype.card Λ ≤ 2 ^ size := pow_le_pow_right₀ (by norm_num) items
  -- The paper's `F_A` has a difference at each flagged call.
  let withDifferences (A : Λ → Bool) := mixed (fun x y => F x y - R x y) R A
  have expand (q : Λ → α × β) : ∑ g, weight S g * mixed F R g.2.2 q - ∏ l, F (q l).1 (q l).2 =
      ∑ A, (∑ g, S.sign (A, g) - 1) * withDifferences A q := by
    simp only [weight, mixed, withDifferences, sub_mul, sum_sub_distrib, one_mul, Fintype.sum_prod_type, mul_assoc,
      ← mul_sum, sum_correction, ← sum_mul]
    rw [← Fintype.prod_sum fun l (b : Bool) => if b then F (q l).1 (q l).2 - R (q l).1 (q l).2 else R (q l).1 (q l).2]
    simp
  have tiny (A : Λ → Bool) (flags : t ≤ (univ.filter fun l => A l).card) :
      Mixture univ (withDifferences A) (2 ^ size * η ^ t) := by
    have small : Mixture univ (withDifferences A) (∏ l, 2 * if A l then η else 1) :=
      .of_norms univ (K := fun l x y => if A l then F x y - R x y else R x y) (fun l => by split_ifs <;> positivity)
        fun l => by cases A l <;> simpa
    rw [prod_mul_distrib, ← prod_filter, prod_const, prod_const, card_univ] at small
    exact small.finish (fun _ => rfl)
      (mul_le_mul many (pow_le_pow_of_le_one η0.le η1 flags) (pow_nonneg η0.le _) (by positivity))
  have coefficients (A : Λ → Bool) : |∑ g, S.sign (A, g) - 1| ≤ 2 * 2 ^ size := by
    have signs : |∑ g, S.sign (A, g)| ≤ 2 ^ size :=
      (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun g _ => S.abs_sign _).trans <| by
        simpa [card_strings] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) S.short
    refine (abs_sub _ _).trans ?_
    linarith [abs_one (α := ℝ), one_le_pow₀ (n := size) (by norm_num : (1 : ℝ) ≤ 2)]
  -- With few flags the coefficient is right, and with many flags the term is tiny.
  have each (A : Λ → Bool) :
      Mixture univ (fun q => (∑ g, S.sign (A, g) - 1) * withDifferences A q) (2 * 2 ^ size * (2 ^ size * η ^ t)) := by
    rcases Nat.le_total (univ.filter fun l => A l).card t with few | flags
    · exact .zero (by positivity) fun q => by rw [S.sum_sign A few, sub_self, zero_mul]
    · exact (tiny A flags).smul (coefficients A)
  refine (Mixture.sum each).finish expand ?_
  calc _ ≤ 2 ^ size * (2 * 2 ^ size * (2 ^ size * η ^ t)) :=
        mul_le_mul_of_nonneg_right (by simpa using many) (by positivity)
    _ = _ := by ring

/-- The two simulations, each with the error `ε`, together do the calls in `B` with `F` and the others with `R`. A copy
of `R` that runs on the trivial pair leaves a constant factor behind. -/
theorem product_error (hR : NormLE R 2) (hF : NormLE F 1) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1)
    (errorR : Mixture univ (fun q => ΦR q - ∏ l, R (q l).1 (q l).2) ε)
    (errorF : Mixture univ (fun q => ΦF q - ∏ r, F (q r).1 (q r).2) ε) {idle : α × β} (accepted : F idle.1 idle.2 = 1)
    {B : Finset Λ} {source : Slot → Option Λ} {slot : Λ → Slot}
    (placed : ∀ l ∈ B, ∀ r, source r = some l ↔ slot l = r) :
    Mixture univ (fun q => ΦR (inSlots Bᶜ some idle q) * ΦF (inSlots B source idle q) -
        ∏ l, if l ∈ B then R idle.1 idle.2 * F (q l).1 (q l).2 else R (q l).1 (q l).2)
      (3 * 2 ^ Fintype.card Λ * ε) := by
  classical
  -- The error of `ΦR` is a mixture on the calls outside `B`, and the error of `ΦF` on those inside.
  have stay : ∀ l ∈ Bᶜ, ∀ r, some r = some l ↔ id l = r := fun l _ r => by simp [eq_comm]
  replace errorR := errorR.inSlots stay idle
  replace errorF := errorF.inSlots placed idle
  simp only [prod_inSlots stay fun _ (p : α × β) => R p.1 p.2, image_id, compl_compl] at errorR
  simp only [prod_inSlots placed fun _ (p : α × β) => F p.1 p.2, accepted, prod_const_one, one_mul] at errorF
  -- So are the true values, with the weights `2 ^ |Λ|` and 1.
  have idles : |∏ _l ∈ B, R idle.1 idle.2| ≤ ∏ _l ∈ B, 2 :=
    (abs_prod _ _).trans_le (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hR.abs_le _ _)
  have allR := (Mixture.of_norms Bᶜ (fun _ => two_pos) fun _ => hR).smul idles
  have allF := Mixture.of_norms B (fun _ => one_pos) fun _ => hF
  rw [prod_mul_prod_compl, prod_const (s := univ), card_univ] at allR
  rw [prod_const_one] at allF
  -- The error of the product has three terms.
  have firstTwo := (errorR.mul errorF ε0).add (errorR.mul allF zero_le_one) le_rfl fun _ => rfl
  refine firstTwo.add (allR.mul errorF ε0) ?_ fun q => ?_
  · linarith [mul_le_mul_of_nonneg_left ε1 ε0,
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n := Fintype.card Λ) (by norm_num : (1 : ℝ) ≤ 2)) ε0]
  · rw [← prod_mul_prod_compl B, prod_congr rfl fun l hl => ite_eq_left hl,
      prod_congr (s₁ := Bᶜ) rfl fun l hl => ite_eq_right (mem_compl.1 hl), prod_mul_distrib]
    ring

/-- **The error of the two simulations**, summed over all guessed bits. -/
theorem simulation_error (items : Fintype.card Λ ≤ size) (hR : NormLE R 2) (hF : NormLE F 1) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1)
    (errorR : Mixture univ (fun q => ΦR q - ∏ l, R (q l).1 (q l).2) ε)
    (errorF : Mixture univ (fun q => ΦF q - ∏ r, F (q r).1 (q r).2) ε) {idle : α × β} (accepted : F idle.1 idle.2 = 1) :
    Mixture univ (fun q => ∑ g, weight S g * term S ΦR ΦF idle g q -
      ∑ g, weight S g * mixed (fun x y => R idle.1 idle.2 * F x y) R g.2.2 q) (3 * 2 ^ (4 * size) * ε) := by
  have many : (2 : ℝ) ^ Fintype.card Λ ≤ 2 ^ size := pow_le_pow_right₀ (by norm_num) items
  have each (g : Choice S) : Mixture univ
      (fun q => weight S g * (term S ΦR ΦF idle g q - mixed (fun x y => R idle.1 idle.2 * F x y) R g.2.2 q))
      (1 * (3 * 2 ^ size * ε)) := by
    by_cases zero : weight S g = 0
    · exact .zero (by positivity) fun q => by rw [zero, zero_mul]
    -- In a term that counts, a call whose mode is set is flagged, and so it has a slot of its own.
    have placed : ∀ l ∈ univ.filter fun l => g.2.2 l, ∀ r, S.source g.2.1 r = some l ↔ S.slot g.2.1 l = r :=
      fun l hl r => (S.source_iff _ _ (left_ne_zero_of_mul zero) r l).trans
        (and_iff_right (of_correction_ne_zero (right_ne_zero_of_mul zero) l (mem_filter.1 hl).2))
    have error := product_error hR hF ε0 ε1 errorR errorF accepted placed
    refine (error.finish (fun q => ?_) (by gcongr 3 * ?_ * ε)).smul (abs_weight_le S g)
    unfold inSlots
    simp only [term, mixed, Option.elim_some, mem_compl, mem_filter, mem_univ, true_and, ite_not]
  have choices : (Fintype.card (Choice S) : ℝ) ≤ 2 ^ (3 * size) := by
    rw [card_strings]
    exact_mod_cast Nat.pow_le_pow_right two_pos (by have := S.short; lengths; omega)
  refine (Mixture.sum each).finish (fun q => by simp only [mul_sub, sum_sub_distrib]) ?_
  exact (mul_le_mul_of_nonneg_right choices (by positivity)).trans_eq (by ring)

end Compacted

/-! ## The step -/

variable [Strings α] [Strings β]

/-- A simulation that is right up to a constant factor `ρ` can be divided by it. -/
theorem Simulates.of_multiple {Φ : (Λ → α × β) → ℝ} {ρ : ℝ} {k : ℕ} (hF : NormLE F 1) (cheap : IsSignedSum Φ s)
    (error : Mixture univ (fun q => Φ q - ρ * ∏ l, F (q l).1 (q l).2) (1 / 2 ^ (E + 1 + k))) (low : 1 / 2 ^ k ≤ ρ)
    (high : ρ ≤ 2 ^ k) : Simulates F Λ (s + 14 * k + 7 * E + 9) E := by
  obtain ⟨a, small, inverse, constant⟩ := exists_reciprocal k (E + 1) low high
  have rounding := (Mixture.of_norms (univ : Finset Λ) (fun _ => one_pos) fun _ => hF).smul inverse
  refine ⟨_, ((constant _).mul cheap).mono (by omega), (error.smul small).add rounding ?_ fun q => by ring⟩
  rw [two_pow_mul_half_pow, prod_const_one, ← two_pow_mul_half_pow 1 E]
  linarith

/-- Powers of a number between 1/2 and 2. -/
theorem pow_bounds_of_near_one {ρ : ℝ} (near : |ρ - 1| ≤ 1 / 2 ^ e) (pos : 0 < e) (n : ℕ) :
    1 / 2 ^ n ≤ ρ ^ n ∧ ρ ^ n ≤ 2 ^ n := by
  obtain ⟨low, high⟩ := abs_le.1 (near.trans (half_pow_le (E := 1) pos))
  rw [pow_one] at low high
  refine ⟨?_, pow_le_pow_left₀ (by linarith) (by linarith) n⟩
  simpa only [div_pow, one_pow] using pow_le_pow_left₀ (by norm_num) (by linarith : 1 / 2 ≤ ρ) n

/-- The sum of the two errors leaves `size + 1` bits of accuracy to spare, for the division. -/
theorem compaction_errors_le (accurate : E + 5 * size + 4 ≤ e * t) :
    3 * 2 ^ (4 * size) * (1 / 2 ^ (E + 5 * size + 4)) + 2 * 2 ^ (3 * size) * (1 / 2 ^ e) ^ t ≤
      (1 : ℝ) / 2 ^ (E + 1 + size) := by
  have tiny : ((1 : ℝ) / 2 ^ e) ^ t ≤ 1 / 2 ^ (E + 5 * size + 4) := by
    rw [div_pow, one_pow, ← pow_mul]
    exact half_pow_le accurate
  have fewer : (2 : ℝ) ^ (3 * size) ≤ 2 ^ (4 * size) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ 3 * 2 ^ (4 * size) * (1 / 2 ^ (E + 5 * size + 4)) +
        5 * 2 ^ (4 * size) * ((1 : ℝ) / 2 ^ (E + 5 * size + 4)) := by gcongr _ + ?_ * ?_ * ?_; norm_num
    _ = _ := by field

/-- **Lemma 19.1.** The calls `Λ` of `F` are simulated by as many calls of `R`, and by a call of `F` for each slot of a
selection. The guessed bits use up `5 * size + 4` bits of accuracy. So the two simulations need that many more, and so
does a product of `t` differences, which has `e * t` bits. -/
theorem Simulates.compact (S : Selection Λ Slot t size) (near : NearOracle R F e) (items : Fintype.card Λ ≤ size)
    (accurate : E + 5 * size + 4 ≤ e * t) (approximate : Simulates R Λ s (E + 5 * size + 4))
    (exact : Simulates F Slot s' (E + 5 * size + 4)) :
    Simulates F Λ (s + s' + 7 * E + 30 * size * (len α + len β + 1) + 15) E := by
  classical
  obtain ⟨ΦR, cheapR, errorR⟩ := approximate
  obtain ⟨ΦF, cheapF, errorF⟩ := exact
  obtain ⟨x₀, y₀, accepted⟩ := near.accepts
  -- On the trivial pair, `R` has a value `ρ` near 1.
  have idle : |R x₀ y₀ - 1| ≤ 1 / 2 ^ e := by simpa only [accepted] using near.close.abs_le x₀ y₀
  -- The new sum is close to the truncated expansion of the product of `ρ F`, which is close to that product.
  have simulation := Compacted.simulation_error S items near.norm_le_two near.norm (by positivity) (half_pow_le_one _)
    errorR errorF (idle := (x₀, y₀)) accepted
  have expansion := Compacted.expansion_error S items near.norm_le_two (near.close_to_multiple idle) (by positivity)
    (half_pow_le_one e)
  have error : Mixture univ (fun q => ∑ g, Compacted.weight S g * Compacted.term S ΦR ΦF (x₀, y₀) g q -
      R x₀ y₀ ^ Fintype.card Λ * ∏ l, F (q l).1 (q l).2) (1 / 2 ^ (E + 1 + Fintype.card Λ)) := by
    refine simulation.add expansion ((compaction_errors_le accurate).trans (half_pow_le (by omega))) fun q => ?_
    simp only [prod_mul_distrib, prod_const, card_univ]
    exact (sub_add_sub_cancel _ _ _).symm
  -- Divide by the power of `ρ`.
  obtain ⟨low, high⟩ := pow_bounds_of_near_one idle (Nat.pos_of_mul_pos_right (by omega : 0 < e * t)) (Fintype.card Λ)
  refine (Simulates.of_multiple near.norm (Compacted.isSignedSum S items cheapR cheapF _) error low high).mono ?_ le_rfl
  linarith [Nat.zero_le (size * (len α + len β))]

end Superlinear.Recursion
