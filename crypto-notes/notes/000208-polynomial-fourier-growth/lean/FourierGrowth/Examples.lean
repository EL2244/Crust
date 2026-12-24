import FourierGrowth.Forrelation
import FourierGrowth.Polynomials.Noise
import FourierGrowth.Polynomials.Radius
/-!
# Checks on the definitions

Theorem 1.1 is restated without any of our definitions. Its hypothesis holds for every XOR of ANDs, the norm and the
forrelation take the expected values, and the conclusion can fail when there is too little noise or too high a degree. A
generator that ignores its seed fails, a large circuit solves Forrelation, and a quantum algorithm without queries does
not. The norm of an AND is computed in `Polynomials/Radius.lean`, and `Forrelation.lean` shows that both sides of the
promise occur.
-/
namespace FourierGrowth
open Finset Cube

variable {n d : ℕ}

/-- Theorem 1.1 with every definition unfolded, in Mathlib's terms alone. -/
theorem polynomial_growth_unfolded {K : Type} [Field K] (P : MvPolynomial (Fin n) K) (hd : 2 ≤ d)
    (degree : P.totalDegree ≤ d) (f : (Fin n → Bool) → Bool)
    (computes : ∀ x, MvPolynomial.eval (fun i => if x i then 1 else 0) P = if f x then 1 else 0) :
    ∑ S : Finset (Fin n), (1 / (11 * (d : ℝ) ^ 2)) ^ S.card *
      |(∑ x, (-1) ^ (f x).toNat * (-1) ^ #{i ∈ S | x i}) / 2 ^ n| ≤ 1 := by
  refine le_of_eq_of_le (sum_congr rfl fun S _ => ?_)
    (polynomial_growth K n d f hd ⟨P, degree, fun x => (computes x).symm⟩).1
  have sign (b : Bool) : bitSign b = (-1) ^ b.toNat := by cases b <;> simp
  have character (x : Fin n → Bool) : chi S x = (-1) ^ #{i ∈ S | x i} := by
    rw [chi, ← prod_const, prod_filter]
    exact prod_congr rfl fun i _ => by cases x i <;> simp
  simp [rho, coeff, ex_unif, plusMinus, sign, character]

/-- An XOR of ANDs, given by the list of the sets of bits in the ANDs. -/
def xorOfAnds : List (Finset (Fin n)) → (Fin n → Bool) → Bool
  | [], _ => false
  | S :: rest, x => decide (∀ i ∈ S, x i) ^^ xorOfAnds rest x

/-- An XOR of ANDs of at most `d` bits has degree at most `d` over F₂. -/
theorem hasDegree_xorOfAnds (P : List (Finset (Fin n))) (small : ∀ S ∈ P, S.card ≤ d) :
    HasDegree (ZMod 2) (xorOfAnds P) d := by
  induction P with
  | nil => exact HasDegreeLEIn.const 0
  | cons S rest ih =>
    rw [List.forall_mem_cons] at small
    have monomial : HasDegree (ZMod 2) (fun x : Fin n → Bool => ∀ i ∈ S, x i) d :=
      ((HasDegreeLEIn.prod_coord S).mono small.1).congr fun x => by simp [cubePoint, prod_boole]
    exact monomial.xor (ih small.2)

/-- Theorem 1.1 in the words of the front page, with no mention of a field. -/
theorem levelL1_xorOfAnds_le (P : List (Finset (Fin n))) (hd : 2 ≤ d) (small : ∀ S ∈ P, S.card ≤ d) (k : ℕ) :
    levelL1 (plusMinus (xorOfAnds P)) k ≤ (11 * (d : ℝ) ^ 2) ^ k :=
  (polynomial_growth (ZMod 2) n d _ hd (hasDegree_xorOfAnds P small)).2 k

/-- The front page, with no mention of a field: behind noise, an XOR of ANDs is exactly a random XOR. -/
theorem xorOfAnds_is_random_parity (P : List (Finset (Fin n))) (hd : 2 ≤ d) (small : ∀ S ∈ P, S.card ≤ d) :
    ∃ choice : Law (Finset (Fin n) × Bool),
      ∀ x, (addNoise (rho d) x).map (xorOfAnds P) = choice.map fun (S, negate) => parity S x ^^ negate :=
  noisy_polynomial_is_random_parity (ZMod 2) n d _ hd (hasDegree_xorOfAnds P small)

/-- The degree is needed: at the noise that suffices for degree 2, the AND of 31 bits has norm above 1. -/
theorem one_lt_noisyNorm_andOfAll : 1 < noisyNorm (rho 2) (plusMinus (andOfAll 31)) := by
  rw [noisyNorm_andOfAll (by norm_num)]
  norm_num [rho]

/-- Without a bound on the degree, no base bounds all levels. -/
theorem exists_lt_levelL1 {b : ℝ} (hb : 0 < b) :
    ∃ (n k : ℕ) (f : (Fin n → Bool) → Bool), b ^ k < levelL1 (plusMinus f) k := by
  by_contra! growth
  obtain ⟨d, large⟩ := exists_nat_gt (2 * b + 2)
  have works : 1 / 2 / b ∈ workingRates d :=
    mem_workingRates_of_bounded (by positivity) fun n f _ => noisyNorm_le_two hb (growth n · f)
  have norm := works.2 d _ (hasDegree_andOfAll _ d)
  have hd : 1 ≤ d := by exact_mod_cast (by linarith : (1 : ℝ) ≤ d)
  rw [noisyNorm_andOfAll hd, add_le_iff_nonpos_right] at norm
  have power := (one_add_mul_le_pow (a := 1 / 2 / b) (by linarith [works.1]) d).trans
    (sub_nonpos.1 (nonpos_of_mul_nonpos_right norm (by positivity)))
  rw [← le_sub_iff_add_le', ← mul_div_assoc, div_le_iff₀ hb] at power
  linarith

/-- An XOR of k bits has norm ρ^k. -/
theorem noisyNorm_parity (ρ : ℝ) (S : Finset (Fin n)) : noisyNorm ρ (plusMinus (parity S)) = ρ ^ S.card := by
  rw [show plusMinus (parity S) = fun x => chi S x from funext (bitSign_parity S)]
  simp [noisyNorm, coeff_chi, apply_ite abs]

/-- Noise is needed: if half of the bits are kept, the AND of two bits is not a random parity. -/
theorem and_is_not_random_parity : ¬∃ choice : Law (Finset (Fin 2) × Bool),
    ∀ x, (addNoise (1 / 2) x).map (andOfAll 2) = choice.map fun (S, negate) => parity S x ^^ negate := by
  intro h
  have norm := (noisyNorm_le_one_iff (ρ := 1 / 2) (by norm_num) (by norm_num) (andOfAll 2)).2 h
  rw [noisyNorm_andOfAll one_le_two] at norm
  norm_num at norm

/-! ## Stability conditions and circuits -/

/-- The field F₂, and the angle ϑ = 1/2 of Figure 1. -/
noncomputable def figureOne : Parameters where
  K := ZMod 2
  ϑ := 1 / 2
  pos := one_half_pos
  small := by linarith [Real.pi_gt_three]

/-- At this angle there is a stability condition in which the whole cube has mass (2 cos (1/4))ⁿ. -/
theorem exists_stability_cube (n : ℕ) : ∃ P : Stability (charge (K := ZMod 2) (n := n) (1 / 2)),
    P.mass (𝒟.of GradedModule.isFinite_cube) = (2 * Real.cos (1 / 4)) ^ n := by
  obtain ⟨𝒮⟩ := stability_conditions_exist figureOne
  obtain ⟨piece, arrow⟩ := isSinglePiece_cube 𝒮 n
  refine ⟨𝒮.P n, ((𝒮.P n).mass_semistable piece).trans ?_⟩
  rw [arrow, norm_smul_arrow (figureOne.scale_pos n).le, Parameters.c]
  norm_num [figureOne]

open Complexity in
/-- The gates of Section 6.1 are allowed: NOT, and AND, OR and MOD_p of any fan-in. -/
theorem andOrMod_gates (p k : ℕ) : GateSet.andOrMod p ⟨1, fun x => !x 0⟩ ∧ GateSet.andOrMod p (.and k) ∧
    GateSet.andOrMod p (.or k) ∧ GateSet.andOrMod p (.mod p k) := by
  refine ⟨⟨.and 1, ⟨1, .inl rfl⟩, fun _ => false, true, ?_⟩, ⟨.and k, ⟨k, .inl rfl⟩, fun _ => false, false, ?_⟩,
    ⟨.and k, ⟨k, .inl rfl⟩, fun _ => true, true, ?_⟩, ⟨.mod p k, ⟨k, .inr rfl⟩, fun _ => false, false, ?_⟩⟩ <;>
  simp [Gate.negate, Gate.and, Gate.or, Gate.mod, funext_iff]
  exact fun x => Bool.eq_iff_iff.2 (by simp)

/-! ## Generators -/

/-- To fool a parity is to have small bias on it. -/
theorem fools_parity_iff (X : Law (Fin n → Bool)) {S : Finset (Fin n)} (hS : S.Nonempty) (ε : ℝ) :
    Fools X (parity S) ε ↔ |X.ex (chi S)| ≤ 2 * ε := by
  have mean (Y : Law (Fin n → Bool)) : Y.ex (zeroOne (parity S)) = (1 - Y.ex (chi S)) / 2 := by
    have sign : chi S = plusMinus (parity S) := (funext (bitSign_parity S)).symm
    rw [sign, plusMinus_eq, Law.ex_sub, Law.ex_const, Law.ex_const_mul]
    ring
  have uniform : (unif (Fin n → Bool)).ex (chi S) = 0 := (ex_chi S).trans (ite_eq_right hS.ne_empty)
  rw [Fools, mean, mean, uniform, abs_le, abs_le]
  constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> linarith

/-- The uniform string has no bias. -/
theorem isBiased_unif : IsBiased 0 (unif (Fin n → Bool)) := fun S hS => by
  rw [show (unif (Fin n → Bool)).ex (chi S) = 0 from (ex_chi S).trans (ite_eq_right hS.ne_empty), abs_zero]

/-- A generator that ignores its seed does not fool a parity. -/
theorem not_fools_of_constant (G : Generator) {r m : ℕ} (hm : 2 ≤ m) {x : Fin n → Bool}
    (constant : ∀ seed, G.output n r m seed = x) {S : Finset (Fin n)} (hS : S.Nonempty) :
    ¬Fools (G.outputLaw n r m) (parity S) (1 / 2 ^ m) := by
  have four : (2 : ℝ) ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hm
  rw [fools_parity_iff _ hS, Generator.outputLaw, Law.ex_map]
  simp only [constant, Law.ex_const, abs_chi, not_le]
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

/-! ## Forrelation -/

/-- For two strings of length N = 2^m, the forrelation is the familiar N^(-3/2) Σ x₀(a) (-1)^(a·b) x₁(b). -/
theorem forrelation_two {m : ℕ} (x : Position 2 m → Bool) : forrelation x =
    (∑ b : Fin m → Bool, ∑ a : Fin m → Bool, bitSign (x (0, a)) * (∏ i, bitSign (a i && b i)) * bitSign (x (1, b))) /
      (√(2 ^ m) * 2 ^ m) := by
  have unfolded : forrelation x =
      (∑ b : Fin m → Bool, hadamard (fun a => bitSign (x (0, a))) b * bitSign (x (1, b))) / 2 ^ m := by
    simp [forrelation, List.ofFn_succ, forrelationOf, ex_unif]
  simp only [unfolded, hadamard, sum_div, sum_mul]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by simp only [Bool.and_comm (b _)]; ring

section
open Complexity Filter Forrelation Shared.Quantum
variable {ℓ : ℕ} {yes no : ℝ}

/-- A large circuit of depth two computes any function: it lists the inputs that are accepted. -/
theorem exists_circuit {ι : Type} [Fintype ι] (p : ℕ) (f : (ι → Bool) → Bool) :
    ∃ s, InSizeDepth (.andOrMod p) f s 2 := by
  classical
  have circuit := InSizeDepth.any (F := fun (z : ι → Bool) (y : {y // f y = true}) => false ^^ decide (∀ v, z v = y.1 v))
    fun y => inSizeDepth_forall y.1 false
  refine ⟨_, (circuit.mono_gates fun g hg => GateSet.andOrMod_iff.2 (.inl hg)).congr fun z => ?_⟩
  rw [Bool.eq_iff_iff]
  simp [← funext_iff]

/-- So the lower bounds speak of circuits that exist. -/
theorem Forrelation.Admissible.exists_circuit (thresholds : Admissible ℓ yes no) (p : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ (f : (Position ℓ m → Bool) → Bool) (s : ℕ),
      SolvesForrelation yes no f ∧ InSizeDepth (.andOrMod p) f s 2 :=
  thresholds.nontrivial.mono fun _ ⟨_, _, f, solves⟩ => (FourierGrowth.exists_circuit p f).elim fun s h => ⟨f, s, solves, h⟩

/-- A quantum algorithm that solves the problem has to query the strings. -/
theorem Forrelation.Admissible.queries_pos (thresholds : Admissible ℓ yes no) {A : QuantumAlgorithm ℓ}
    (solves : QuantumSolvesForrelation yes no A) : ∀ᶠ m : ℕ in atTop, 0 < queries A m := by
  filter_upwards [thresholds.nontrivial] with m ⟨⟨x, high⟩, ⟨y, low⟩, _⟩
  refine Nat.pos_of_ne_zero fun none => ?_
  have same (code : List ((ℕ ⊕ Fin ℓ) × List ℕ)) (free : code.countP (·.1.isRight) = 0) :
      codeOp (Sum.elim numberedGate (queryGate x)) (A.qubits m) code =
        codeOp (Sum.elim numberedGate (queryGate y)) (A.qubits m) code := by
    induction code with
    | nil => rfl
    | cons c rest ih =>
      obtain ⟨gate | j, wires⟩ := c
      · rw [codeOp, codeOp, ih (by simpa using free)]
        rfl
      · simp at free
  have accepts := (solves m x).1 high
  have rejects := (solves m y).2 low
  rw [QProgram.prob, same _ none] at accepts
  rw [QProgram.prob] at rejects
  linarith

end

end FourierGrowth
