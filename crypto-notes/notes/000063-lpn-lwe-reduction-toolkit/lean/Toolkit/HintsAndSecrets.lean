import Toolkit.StandardForms
import Toolkit.HintsAndSecrets.MoveSecret
import Toolkit.HintsAndSecrets.ExactEquations.LargeKernel
import Toolkit.HintsAndSecrets.NoiseHints.TestGuess
import Toolkit.HintsAndSecrets.BitSecret.SmallLeakage
import Toolkit.HintsAndSecrets.TernaryWeight.Rotation
/-!
# Section 5: hints and small secrets

A protocol may reveal something about the secret or the error, and an implementer would like a secret with small
entries. In each of the four reductions the uniform matrix absorbs a change that the solver cannot see.

* Further columns bring unknowns that the reduction chooses itself, and these supply exact equations on the secret.
* An added matrix of low rank tests a guess about the error.
* A pseudorandom matrix hides a binary secret.
* A change of basis turns a binary secret into a ternary one of fixed weight.
-/
namespace Toolkit
noncomputable section
open Classical Cryptography Law Matrix
open Fintype (card card_fin)
variable {B : Operations} {ρ k g n m c c' : ℕ}

/-!
## Equations on the secret

An exact equation lets an attacker eliminate one unknown. It does no more harm than that: the reduction puts the secret
that it does not know where the equations do not see it.
-/

/-- Let `W` have a left inverse, and let `H W = 0`. Draw a uniform `w`, and change the secret from `s` to `W s + w`. The new
secret is uniform, and its hint is `H w`, which the reduction knows. -/
theorem ExactEquations.secret_in_kernel {R : Type} [CommRing R] [Finite R] [Arith B R] {N : ℕ} (χ : Law (Fin m → R))
    {W : Matrix (Fin N) (Fin n) R} {L : Matrix (Fin n) (Fin N) R} {H : Matrix (Fin k) (Fin N) R}
    (inverse : L * W = 1) (kernel : H * W = 0) :
    Reduces B (Plain R n m χ).adv ((Plain R N m χ).withHint fun s _ => H *ᵥ s).adv
      1 1 (4 * (m + k + 2) * (N + 1) * (n + 3)) fun ε => ε := by
  refine .of_maps (f := fun x => do let w ← unif _; let y ← moveSecret W L w x; pure (y, H *ᵥ w)) ?steps
    (Law.ext' fun F => ?real) (Law.ext' fun F => ?random)
  case steps =>
    have move := moveSecret_program (B := B) (m := Fin m) W L
    prog [move]; cost
  case real =>
    simp only [decision_def, NoisyEquations.withHint, ex_bind', ex_pure',
      ex_comm (unif (Matrix (Fin m) (Fin _) R)) (unif (Fin _ → R)),
      ex_comm (unif (Matrix (Fin m) (Fin _) R)) χ, moveSecret_real inverse]
    refine (ex_congr _ fun s => ?_).trans (ex_const _ _)
    rw [ex_comm]
    refine (ex_congr _ fun w => ?_).trans (ex_unif_add_left (W *ᵥ s) _)
    have hint : H *ᵥ (W *ᵥ s + w) = H *ᵥ w := by rw [mulVec_add, mulVec_mulVec, kernel, zero_mulVec, zero_add]
    simp only [hint]
  case random =>
    simp only [decision_def, NoisyEquations.withHint, ex_bind', ex_pure', ex_const, ex_comm _ (unif (Fin N → R)),
      moveSecret_random inverse]

/-- **Theorem 5.1.** There is such a matrix `W` for every modulus. -/
theorem exact_equations : ExactEquations := by
  intro B q n m k _ _ χ H
  obtain ⟨W, L, inverse, kernel⟩ := ExactEquations.large_kernel H
  exact (ExactEquations.secret_in_kernel χ inverse kernel).cost (by cost)

/-- The numerical case is the theorem at `k = 64`. -/
theorem exact_equations_sized : ExactEquations.Sized := fun B _ H =>
  (exact_equations B (2 ^ 15) 640 1024 64 _ H).cost (by norm_num)

/-!
## Equations on the error

The reduction does not know `e`, so it guesses the hint `Z e`. For a decision problem that is not enough, since the
solver's behavior on wrong guesses might cancel its advantage on the right one. The remedy is `testGuess`, which keeps the
instance if the guess is right and destroys it otherwise.
-/

namespace NoiseHints
variable {F : Type} [Field F] [Fintype F] (χ : Law (Fin m → F)) (Z : Matrix (Fin k) (Fin m) F)
  (D : Samples F (Fin m) (Fin n) × (Fin k → F) → Law Bool)

/-- The part of the solver's advantage that comes from the errors with the hint `y`. -/
def share (y : Fin k → F) : ℝ := χ.ex fun e => if Z *ᵥ e = y then gapAt (fun x => D (x, y)) e else 0

/-- The program for the guess `y` measures that part. -/
theorem share_le {Y : Matrix (Fin m) (Fin k) F} (hY : Z * Y * Z = Z) (wide : k ≤ n) (y : Fin k → F) :
    |share χ Z D y|
      ≤ (Plain F n m χ).adv (fun x => testGuess Z Y y x >>= fun x' => D (x', y)) + (card F : ℝ)⁻¹ ^ (n - k) := by
  rw [show (Plain F n m χ).adv _ = _ from adv_eq_gapAt χ _, ← sub_le_iff_le_add']
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [share, ← ex_sub]
  refine (abs_ex_le _ _).trans (ex_le_const _ fun e => ?_)
  split_ifs with guess
  · rw [← guess, right_guess hY, sub_self, abs_zero]
    positivity
  · simpa only [zero_sub, abs_neg, card_fin] using wrong_guess hY (by simpa) (fun x => D (x, y)) guess

/-- Split the advantage according to the value of the hint. The values outside `S` count with their probability. -/
theorem adv_le_shares (S : Finset (Fin k → F)) :
    ((Plain F n m χ).withHint fun _ e => Z *ᵥ e).adv D ≤ ∑ y ∈ S, |share χ Z D y| + χ.pr (Z *ᵥ · ∉ S) := by
  let f (y : Fin k → F) (e : Fin m → F) := gapAt (fun x => D (x, y)) e
  have mean : ((Plain F n m χ).withHint fun _ e => Z *ᵥ e).adv D = |χ.ex fun e => f (Z *ᵥ e) e| := by
    simp only [f, Decision.adv_eq, NoisyEquations.withHint, gapAt, ex_bind', ex_pure', ex_sub, ex_const, ex_comm _ χ, acc]
  have by_hint (e : Fin m → F) :
      f (Z *ᵥ e) e = (∑ y ∈ S, if Z *ᵥ e = y then f y e else 0) + if Z *ᵥ e ∈ S then 0 else f (Z *ᵥ e) e := by
    rw [Finset.sum_ite_eq]; split <;> simp
  rw [mean, ex_congr _ by_hint, ex_add, ex_sum]
  refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ((abs_ex_le _ _).trans (ex_mono _ fun e => ?_)))
  by_cases likely : Z *ᵥ e ∈ S <;> simp [likely, f, abs_gapAt_le]

end NoiseHints

open NoiseHints in
/-- **Theorem 5.2.** There is one program for each guess in `S`. -/
theorem noise_hints : NoiseHints := by
  intro B F _ _ _ n m k χ Z S wide
  obtain ⟨Y, hY⟩ := Z.exists_mul_mul_eq_self
  let guess (i : Fin S.card) : Fin k → F := S.equivFin.symm i
  refine ⟨fun i D x => testGuess Z Y (guess i) x >>= fun x' => D (x', guess i), fun i => ?_, fun D ε small => ?_⟩
  · exact ((Calls.ask (Computes.id.pair Computes.const)).after (testGuess_program Z Y _)).le le_rfl (by cost)
  have each : ∀ y ∈ S, |share χ Z D y| ≤ ε + (card F : ℝ)⁻¹ ^ (n - k) := fun y mem =>
    (share_le χ Z D hY wide y).trans (add_le_add (by simpa [guess] using small (S.equivFin ⟨y, mem⟩)) le_rfl)
  refine (adv_le_shares χ Z D S).trans (add_le_add ((Finset.sum_le_sum each).trans_eq ?_) le_rfl)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Here `S` is the set of all `2 ^ 16` values of the hint. -/
theorem noise_hints_sized : NoiseHints.Sized := fun B _ Z => by
  have r := noise_hints B (ZMod 2) 16384 32768 16 (exactWeight _ _ 160) Z Finset.univ (by norm_num)
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, card_fin] at r
  refine r.le le_rfl (by norm_num) fun ε => ?_
  have rank : ((2 : ℕ) : ℝ)⁻¹ ^ (16384 - 16) ≤ 2⁻¹ ^ (16 + 256) := half_pow_le (by norm_num)
  generalize ((2 : ℕ) : ℝ)⁻¹ ^ (16384 - 16) = δ at rank
  rw [pow_add] at rank
  generalize (2 : ℝ)⁻¹ ^ 256 = δ' at rank
  simp only [Finset.mem_univ, not_true, pr_false]
  norm_num at rank ⊢; linarith

/-!
## Binary secrets

Replace the uniform matrix by `L S + X`, where `L` is uniform with `k` columns and both `S` and `X` are small. By LWE in
dimension `k` the solver cannot notice. The labels then reveal only the `k` small integers `S s` (Step 1). One inner product
with the secret is enough to make all labels uniform (Step 2), and a long enough secret keeps the entropy for it (Step 3).
-/

namespace BitSecret
variable {R : Type} [CommRing R] [Finite R] [Arith B R] {ψ : Law R} {σ : Law (Fin n → R)}

/-- The matrix `L S + X` looks uniform: its `n` columns are the labels of `n` secrets in normal form, with the one
matrix `L`. -/
theorem matrix_looks_uniform (res : LocalWithResidue R ρ) (inv : Inverts B R c) (draw : Draws B ψ c) (k_pos : 1 ≤ k)
    (n_pos : 1 ≤ n) (g m : ℕ) :
    Reduces B (Plain R k (k + g + m) (ψ.iid _)).adv (vsUniform (nearLowRank (Fin m) (Fin n) (Fin k) ψ)).adv
      n 1 (NormalForm.steps k g m c + n * (2 * (m + 1) * (k + 3) + k * (c + 1) + m * (c + 1)))
      fun ε => n * (ε / spanProbability ρ k g) := by
  have drawVector (l : ℕ) : Draws B (ψ.iid (Fin l)) (l * (c + 1)) := (Program.pi fun _ => draw).le (by simp)
  have normal := (NormalForm.reduces res inv k_pos g m ψ).decision
  have many := (many_secrets B R k m n _ _ _ _ n_pos (drawVector k) (drawVector m)).1
  refine (normal.then many).thenMap (fun x => pure x.2) 0 Computes.id.snd (by omega)
    (Law.ext' fun F => ?_) (Law.ext' fun F => ?_)
  · simp only [NoisyEquations.manySecrets, nearLowRank, ex_bind', ex_pure']
  · simp only [ex_bind', ex_pure', ex_unif_pair, ex_const]

/-- The distinguishers `D₀` and `D₁` differ by the solver's advantage on a uniform matrix, and by at most `2 Δ` on `L S + X`.
So one of them tells these matrices apart. -/
theorem two_distinguishers {Δ : ℝ} (symmetric : ψ.map Neg.neg = ψ) (binary : ∀ s ∈ σ.support, IsBinary s)
    (hash : NearlyUniform σ (entries (Fin k) (Fin n) ψ) Δ) (drawError : Draws B ψ c) (drawSecret : Draws B σ c') (m : ℕ) :
    Reduces B (vsUniform (nearLowRank (Fin m) (Fin n) (Fin k) ψ)).adv
      (noisy (unif _) σ (sumOfColumns (Fin m) (Fin n) ψ)).adv
      2 1 (c' + (m + 2) * (n + 1) * (c + 23)) fun ε => 2 * ε + 2 * Δ := by
  refine ⟨fun δ : Fin 2 => distinguisher σ ψ (δ : ℕ),
    fun δ => (distinguisher_calls drawError drawSecret _).le le_rfl (by simp), fun D ε small => ?_⟩
  have zero := small 0
  have one := small 1
  simp only [Decision.adv_eq, vsUniform, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, abs_le] at zero one
  have agree := abs_le.1 (agree_on_nearLowRank symmetric binary hash D)
  rw [← differ_on_uniform binary, abs_le]
  constructor <;> linarith

end BitSecret

open BitSecret in
/-- **Theorem 5.3.** Step 3 supplies `Δ`, and the two reductions above are composed. -/
theorem bit_secret : BitSecret := by
  intro B q ρ k g n m η c c' _ _ σ γ power k_pos n_pos η_pos binary entropy inv drawError drawSecret
  have symmetric : (inRing (ZMod q) (Bin η)).map Neg.neg = inRing (ZMod q) (Bin η) := by
    conv_rhs => rw [← Bin_neg]
    simp [inRing]
  have hash := inner_product_nearly_uniform (k := Fin k) (η := η)
    (by rw [card_fin]; exact_mod_cast Nat.mul_pos η_pos n_pos) binary entropy
  have r := (matrix_looks_uniform power.local inv drawError k_pos n_pos g m).trans
    (two_distinguishers symmetric binary hash drawError drawSecret m)
  simp only [sumOfColumns_binomial, card_fin, Nat.card_zmod, mul_comm n 2] at r
  exact r.le le_rfl (by unfold NormalForm.steps gaussCost; ring_nf; omega) fun ε => le_of_eq (by ring)

/-- The additive term of the numerical case, by an inequality between integers. -/
theorem BitSecret.root_le {q a bits : ℕ} {x : ℝ} (nonneg : 0 ≤ x) (factor : x ≤ a) (enough : q * a ^ k * 4 ^ bits ≤ 2 ^ n) :
    √(q * x ^ k * 2⁻¹ ^ n) ≤ 2⁻¹ ^ bits := by
  rw [Real.sqrt_le_left (by positivity), ← pow_mul, mul_comm bits, pow_mul, show (2⁻¹ : ℝ) ^ 2 = 4⁻¹ by norm_num, inv_pow,
    inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (q : ℝ) * x ^ k * 4 ^ bits ≤ q * a ^ k * 4 ^ bits := by gcongr
    _ ≤ 2 ^ n := by exact_mod_cast enough

/-- There are ten spare samples, and each of the 640 rows of `S` costs a factor of at most 635. -/
theorem bit_secret_sized : BitSecret.Sized := fun B _ inv drawError drawBit => by
  have : Fact (1 < 2 ^ 15) := ⟨by norm_num⟩
  have r := bit_secret B (2 ^ 15) 2 640 10 6272 8192 16 40 (6272 * 2) ((inRing _ fairBit).iid _) (2⁻¹ ^ 6272)
    ⟨Nat.prime_two, 14, rfl⟩ (by norm_num) (by norm_num) (by norm_num) fairBits_binary
    (fun s => (mass_fairBits_le s).trans (by rw [card_fin])) inv drawError ((Program.pi fun _ => drawBit).le (by simp))
  refine r.round (by norm_num) (Decision.adv_nonneg _) (by norm_num) fun ε nonneg => add_le_add ?_ ?_
  · have spare : (1.001 : ℝ)⁻¹ ≤ spanProbability 2 640 10 :=
      le_trans (by norm_num) (le_fullRank (q := (2 : ℕ)) (by norm_num) 640 10)
    exact (div_le_mul (by norm_num) spare _ (mul_nonneg (by norm_num) nonneg)).trans (by push_cast; linarith)
  · have root : √((16 : ℕ) * (6272 : ℕ)) ≤ 317 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    exact BitSecret.root_le (a := 635) (by positivity) ((by linarith : _ ≤ (635 : ℝ)).trans (by norm_num))
      (by decide +kernel)

/-!
## Ternary secrets of fixed weight

The four points of `{0, 1}²`, turned by 45 degrees about their center and scaled, are the four ternary vectors of weight
one. So a change of basis turns a binary secret into a ternary secret of fixed weight.
-/

namespace TernaryWeight
variable {R : Type} [CommRing R] [Finite R] [Arith B R]

/-- A secret `x` reduces to the secret `M x + v`, if `M` has a left inverse. -/
theorem change_basis {M : Matrix (Fin n) (Fin k) R} {L : Matrix (Fin k) (Fin n) R} (inverse : L * M = 1) (v : Fin n → R)
    (σ : Law (Fin k → R)) (χ : Law (Fin m → R)) :
    Reduces B (noisy (unif _) σ χ).adv (noisy (unif _) (σ.map (M *ᵥ · + v)) χ).adv
      1 1 (n + 4 * (m + 1) * (n + 1) * (k + 3)) fun ε => ε := by
  refine .of_maps (f := moveSecret M L v) (((moveSecret_program M L).call₂ Computes.const Computes.id).le (by cost))
    (Law.ext' fun F => ?_) (Law.ext' fun F => ?_)
  · simp only [noisy_def, ex_bind', ex_pure', ex_map, ex_comm (unif _) σ, ex_comm (unif _) χ, moveSecret_real inverse]
  · simp only [noisy_def, ex_bind', ex_pure', moveSecret_random inverse]

/-- The reduction can add errors of its own to the labels. -/
theorem add_errors {φ : Law R} (draw : Draws B φ c) (σ : Law (Fin n → R)) (ψ : Law R) :
    Reduces B (noisy (unif _) σ (ψ.iid (Fin m))).adv (noisy (unif _) σ ((conv ψ φ).iid (Fin m))).adv
      1 1 (m * (c + 3) + 1) fun ε => ε := by
  have drawVector : Draws B (φ.iid (Fin m)) _ := Program.pi fun _ => draw
  rw [show (conv ψ φ).iid (Fin m) = _ from (conv_pi _ _).symm]
  refine .of_maps (f := fun x => do let e ← φ.iid (Fin m); pure (x.1, x.2 + e))
    ((drawVector.draw.bind (Computes.id.fst.fst.pair (Computes.id.fst.snd.addVec Computes.id.snd))).le (by cost))
    (by simp only [noisy_def, conv, bind_assoc, pure_bind, add_assoc]) (Law.ext' fun F => ?_)
  simp only [noisy_def, ex_bind', ex_pure']
  exact ex_congr _ fun A => by rw [ex_comm]; simp only [ex_unif_add_right _ fun b => F (A, b), ex_const]

end TernaryWeight

open TernaryWeight in
/-- **Theorem 5.4.** Pass to the normal form, whose secret is binary. Rotate the secret, shuffle it, and add errors
from `φ`. -/
theorem ternary_weight : TernaryWeight := by
  intro B q ρ k g n m h c c' _ _ _ φ power odd h_pos hk k_le inv drawError drawShuffle
  have := power.local.nontrivial
  obtain ⟨kn, kh⟩ := le_min_iff.1 k_le
  have unit : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 (let ⟨_, _, hq⟩ := power; hq ▸ odd.pow))
  obtain ⟨M, L, v, inverse, image⟩ := exists_rotation unit hk kh kn
  let β := inRing (ZMod q) fairBit
  have binary := (NormalForm.reduces power.local inv (h_pos.trans hk) g m β).decision
  have rotated := change_basis (B := B) inverse v (β.iid _) (β.iid (Fin m))
  have isTernary : ∀ s ∈ ((β.iid _).map (M *ᵥ · + v)).support, IsTernary h s := fun s drawn => by
    obtain ⟨x, possible, rfl⟩ := mem_support_map.1 drawn
    exact image x (fairBits_binary x possible)
  have shuffled := shuffle_secret isTernary drawShuffle (β.iid (Fin m))
  have wider := add_errors (m := m) drawError (ternary q n h) β
  rw [← inRing_conv] at wider
  refine (((binary.then rotated).then shuffled).then wider).cost ?_
  obtain ⟨zeros, rfl⟩ := Nat.exists_eq_add_of_le kn
  unfold NormalForm.steps gaussCost
  ring_nf; omega

/-- A fair bit plus a draw from `{-1, 0}` is a centered binomial error. -/
theorem ternary_weight_sized : TernaryWeight.Sized := fun B _ inv drawError drawShuffle => by
  have r := ternary_weight B 12289 12289 1024 0 1024 1024 512 40 _ _ ⟨by norm_num, 0, by norm_num⟩ ⟨6144, rfl⟩
    (by norm_num) (by norm_num) (by norm_num) inv (drawError.le (by norm_num)) drawShuffle
  rw [Bin_one]
  exact r.round one_pos (Decision.adv_nonneg _) (by norm_num)
    (div_le_mul (by norm_num) (le_trans (by norm_num) (le_fullRank (q := (12289 : ℕ)) (by norm_num) 1024 0)))

end
end Toolkit
