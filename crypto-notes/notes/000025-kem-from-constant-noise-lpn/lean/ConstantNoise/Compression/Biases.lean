import ConstantNoise.Compression.Uniform

/-! # Biased bits and the polar transform

A bit of scaled bias t has the density 1 ± t / 64 with respect to a fair bit. The density is affine in t, so a rounding
that preserves the mean of t does not change it. An inner node draws the sum of two biased bits first, and then the second bit
given the sum. By Bayes' rule, the product of these two densities is the density of the pair (`polar_step`). -/

noncomputable section
namespace ConstantNoise.Compression
open Finset
variable {l : ℕ} {t t' : ℤ}

/-- (-1)^u t -/
def signed (u : F2) (t : ℤ) : ℤ := if u = 0 then t else -t

def bitDensity (t : ℤ) (e : F2) : ℝ := 1 + signed e t / 64

/-- The probability of the word `e` under independent bits of scaled biases `t`, times 2^l. -/
def density (t : Fin l → ℤ) (e : Str l) : ℝ := ∏ i, bitDensity (t i) (e i)

theorem abs_signed (u : F2) (t : ℤ) : |signed u t| = |t| := by unfold signed; split <;> simp

/-- Every entry is 64 times a bias. -/
def Scaled (t : Fin l → ℤ) : Prop := ∀ i, |t i| ≤ 64

theorem ex_density (μ : Fin l → Law ℤ) (e : Str l) :
    ((Law.pi μ).ex fun t => density t e) = ∏ i, (μ i).ex fun t => bitDensity t (e i) :=
  Law.ex_pi_prod μ fun i t => bitDensity t (e i)

/-- A noise matrix is a word of independent bits of scaled bias 56. -/
theorem mass_noise {rows : ℕ} (length : l = rows * 64) (e : Str l) :
    Nat.card (Fin rows → Str 64) * ((bernoulliBits (Fin 64) (1 / 16)).iid (Fin rows)).mass (reread e) =
      density (fun _ => 56) e := by
  subst length
  have bits (i r) : (reread e : Fin rows → Str 64) i r = e (finProdFinEquiv (i, r)) := by
    rw [reread, ofBits_array, ofBits_str, ← tape_str_val e]
    exact congrArg (tape e) (show i * (64 * 1) + r.val = r + 64 * i by omega)
  have one (x : F2) : bitDensity 56 x = 2 * if x = 1 then 1 / 16 else 1 - 1 / 16 := by
    rcases x.eq_zero_or_one with rfl | rfl <;> norm_num [bitDensity, signed]
  rw [density, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type, Law.mass_pi, Nat.card_eq_fintype_card]
  simp only [mass_bernoulli (p := 1 / 16) (by norm_num) (by norm_num), bits, one, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]

/-! ## Uniform digits -/

/-- A uniform number below `b`, or 0 if `b = 0`. -/
def digitBelow (b : ℕ) : Law ℕ := law fun d : Fin (b - 1 + 1) => d.val

theorem ex_digitBelow (b : ℕ) (φ : ℕ → ℝ) : b * (digitBelow b).ex φ = ∑ d ∈ range b, φ d := by
  rcases b with _ | b
  · simp
  rw [digitBelow, ex_law, ex_unif, Fin.sum_univ_eq_sum_range, Fintype.card_fin, Nat.add_sub_cancel]
  field_simp

theorem law_num (bits : ℕ) : law (num : Str bits → ℕ) = digitBelow (2 ^ bits) :=
  law_equiv ((Complexity.binEquiv bits).symm.trans (finCongr (Nat.sub_add_cancel Nat.one_le_two_pow).symm)) Fin.val

theorem sum_range_ite {b c : ℕ} (le : c ≤ b) (x y : ℝ) : (∑ d ∈ range b, if d < c then x else y) = c * x + (b - c) * y := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [sum_range_add, sum_congr rfl fun d h => ite_eq_left (mem_range.1 h)]
  simp

theorem ex_num_lt {bits c : ℕ} (le : c ≤ 2 ^ bits) (x y : ℝ) :
    ((unif (Str bits)).ex fun coin => if num coin < c then x else y) = (c * x + (2 ^ bits - c) * y) / 2 ^ bits := by
  rw [eq_div_iff (by positivity), mul_comm]
  simpa only [← law_num, ex_law, sum_range_ite le, Nat.cast_pow, Nat.cast_ofNat] using
    ex_digitBelow (2 ^ bits) fun d => if d < c then x else y

/-- The bit that a plain leaf draws. -/
def biasedBit (t : ℤ) : Law F2 := law fun coin : Str 7 => if num coin < 64 - t then 1 else 0

theorem ex_biasedBit (h : |t| ≤ 64) (φ : F2 → ℝ) : (biasedBit t).ex φ = (unif F2).ex fun e => bitDensity t e * φ e := by
  rw [abs_le] at h
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, t = 64 - c := ⟨(64 - t).toNat, by omega⟩
  simp only [biasedBit, ex_law, sub_sub_cancel, Nat.cast_lt, apply_ite φ]
  rw [ex_num_lt (by omega), ex_unif_F2]
  simp [bitDensity, signed]; ring

def biasedWord (t : Fin l → ℤ) : Law (Str l) := Law.pi fun i => biasedBit (t i)

theorem ex_biasedWord {t : Fin l → ℤ} (h : Scaled t) (φ : Str l → ℝ) :
    (biasedWord t).ex φ = (unif (Str l)).ex fun e => density t e * φ e := by
  have mass (i e) : (biasedBit (t i)).mass e = (unif F2).mass e * bitDensity (t i) e := by
    rw [Law.mass_def, Law.pr_eq, ex_biasedBit (h i), Law.ex_eq_sum_mass]; simp
  simp only [biasedWord, Law.ex_eq_sum_mass, unif_fun, Law.mass_pi, mass, prod_mul_distrib, density, mul_assoc]

/-! ## Rounding -/

def rounded (x : ℤ) (b : ℕ) : Law ℤ := (digitBelow b).map (roundWith x b)

/-- The rounding of x / b gives the two nearest integers, with the weights that preserve the mean. -/
theorem sum_round (x : ℕ) {b : ℕ} (pos : 0 < b) (φ : ℕ → ℝ) :
    ∑ d ∈ range b, φ ((x + d) / b) = (b - x % b : ℕ) * φ (x / b) + (x % b : ℕ) * φ (x / b + 1) := by
  have lt := Nat.mod_lt x pos
  rw [sum_congr rfl (g := fun d => if d < b - x % b then φ (x / b) else φ (x / b + 1)) fun d hd => ?_,
    sum_range_ite (by omega)]
  · rw [Nat.cast_sub lt.le, sub_sub_cancel]
  rw [mem_range] at hd
  rw [Nat.add_div pos, Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd]
  split_ifs <;> first | rfl | omega

theorem ex_rounded (x : ℤ) {b : ℕ} (pos : 0 < b) (e : F2) :
    b * ((rounded x b).ex fun t => bitDensity t e) = b + signed e x / 64 := by
  have split : (x : ℝ) = x.sign * (b * (x.natAbs / b : ℕ) + (x.natAbs % b : ℕ)) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ← Int.cast_natCast, ← Int.cast_mul, Int.sign_mul_natAbs]
  rw [rounded, Law.ex_map, ex_digitBelow]
  refine (sum_round x.natAbs pos fun q => bitDensity (x.sign * q) e).trans ?_
  rw [Nat.cast_sub (Nat.mod_lt _ pos).le]
  generalize x.natAbs / b = q, x.natAbs % b = r at split
  simp only [bitDensity, signed]
  split <;> push_cast <;> rw [split] <;> ring

theorem abs_rounded_le {x : ℤ} {b : ℕ} (range : |x| ≤ 64 * b) (mem : t ∈ (rounded x b).support) : |t| ≤ 64 := by
  obtain ⟨d, rfl⟩ := (mem_support_law (X := fun d : Fin (b - 1 + 1) => roundWith x b d)).1 mem
  rw [abs_le] at range ⊢
  have : (x.natAbs + d) / b ≤ 64 := by
    rcases b.eq_zero_or_pos with rfl | pos
    exacts [by simp, Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))]
  rw [roundWith]
  generalize (x.natAbs + d) / b = q at this
  rcases Int.sign_trichotomy x with e | e | e <;> rw [e] <;> omega

/-! ## One pair of positions -/

/-- The left child draws u = e + e'. -/
def leftBias (t t' : ℤ) : Law ℤ := rounded (t * t') 64

/-- 8192 times the probability that e + e' = u. -/
def digitBound (u : F2) (t t' : ℤ) : ℕ := (4096 + signed u t * t').toNat

/-- The right child draws e' given u, by Bayes' rule. -/
def rightBias (u : F2) (t t' : ℤ) : Law ℤ := rounded (4096 * (signed u t + t')) (digitBound u t t')

section Pair
variable (h : |t| ≤ 64) (h' : |t'| ≤ 64)
include h h'

theorem digitBound_spec (u : F2) : digitBound u t t' = 4096 + signed u t * t' ∧ digitBound u t t' ≤ 8192 ∧
    |4096 * (signed u t + t')| ≤ 64 * digitBound u t t' := by
  obtain ⟨_, _⟩ := abs_le.1 ((abs_signed u t).trans_le h)
  obtain ⟨_, _⟩ := abs_le.1 h'
  have : signed u t * t' ≤ 4096 := by nlinarith
  have : 64 * (signed u t + t') ≤ 4096 + signed u t * t' := by nlinarith
  have : -(64 * (signed u t + t')) ≤ 4096 + signed u t * t' := by nlinarith
  rw [abs_le, digitBound]
  omega

theorem abs_leftBias_le {x : ℤ} (mem : x ∈ (leftBias t t').support) : |x| ≤ 64 :=
  abs_rounded_le ((abs_mul t t').trans_le (mul_le_mul h h' (abs_nonneg _) (by norm_num))) mem

theorem abs_rightBias_le {u : F2} {x : ℤ} (mem : x ∈ (rightBias u t t').support) : |x| ≤ 64 :=
  abs_rounded_le (digitBound_spec h h' u).2.2 mem

theorem ex_leftBias (u : F2) : ((leftBias t t').ex fun x => bitDensity x u) = digitBound u t t' / 4096 := by
  have mean := ex_rounded (t * t') (b := 64) (by omega) u
  have bound : (digitBound u t t' : ℝ) = 4096 + signed u (t * t') := by
    rw [← Int.cast_natCast, (digitBound_spec h h' u).1]; unfold signed; split <;> simp
  rw [leftBias, bound]; push_cast at mean; linarith

/-- **The pair (u + u', u') is distributed like (e, e').** -/
theorem polar_step (u u' : F2) :
    ((leftBias t t').ex fun x => bitDensity x u) * ((rightBias u t t').ex fun x => bitDensity x u') =
      bitDensity t (u + u') * bitDensity t' u' := by
  obtain ⟨bound, -, range⟩ := digitBound_spec h h' u
  have mean : digitBound u t t' * ((rightBias u t t').ex fun x => bitDensity x u') =
      digitBound u t t' + signed u' (4096 * (signed u t + t')) / 64 := by
    rcases (digitBound u t t').eq_zero_or_pos with zero | pos
    · rw [zero] at range ⊢
      rw [abs_nonpos_iff.1 range]; simp [signed]
    · exact ex_rounded _ pos u'
  rw [ex_leftBias h h', div_mul_eq_mul_div, mean, ← Int.cast_natCast, bound]
  rcases u.eq_zero_or_one with rfl | rfl <;> rcases u'.eq_zero_or_one with rfl | rfl <;>
    simp [bitDensity, signed, show (1 + 1 : F2) = 0 from rfl] <;> ring

end Pair

/-! ## All positions of an inner node -/

def leftBiases (t : Fin (l + l) → ℤ) : Law (Fin l → ℤ) := Law.pi fun i => leftBias (front t i) (back t i)

def rightBiases (u : Str l) (t : Fin (l + l) → ℤ) : Law (Fin l → ℤ) := Law.pi fun i => rightBias (u i) (front t i) (back t i)

variable {t : Fin (l + l) → ℤ} {child : Fin l → ℤ}

theorem Scaled.left (h : Scaled t) (mem : child ∈ (leftBiases t).support) : Scaled child :=
  fun i => abs_leftBias_le (h _) (h _) (Law.mem_support_pi.1 mem i)

theorem Scaled.right (h : Scaled t) {u : Str l} (mem : child ∈ (rightBiases u t).support) : Scaled child :=
  fun i => abs_rightBias_le (h _) (h _) (Law.mem_support_pi.1 mem i)

theorem density_merge (h : Scaled t) (u u' : Str l) : density t (merge u u') =
    ((leftBiases t).ex fun t₁ => density t₁ u) * (rightBiases u t).ex fun t₂ => density t₂ u' := by
  rw [leftBiases, rightBiases, ex_density, ex_density, density, Fin.prod_univ_add, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [merge, Fin.append_left, Fin.append_right]
  exact (polar_step (h _) (h _) (u i) (u' i)).symm

/-- If the left child can return `u`, then the bounds of the digits are positive. -/
theorem digitBound_pos (h : Scaled t) {u : Str l} (possible : 0 < (leftBiases t).ex fun t₁ => density t₁ u) (i : Fin l) :
    0 < digitBound (u i) (front t i) (back t i) := by
  refine Nat.pos_of_ne_zero fun zero => possible.ne' ?_
  rw [leftBiases, ex_density]
  exact prod_eq_zero (mem_univ i) (by rw [ex_leftBias (t := front t i) (t' := back t i) (h _) (h _), zero]; simp)

end ConstantNoise.Compression
