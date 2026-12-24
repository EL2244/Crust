import DecodingToLWE.Tools.GoldreichLevin

/-! # A distinguisher finds the solution (Lemma 7.3)

In hybrid `i`, a uniform multiple of `2 ^ i` is added to the target of a subset sum. Hybrid 0 is uniform and hybrid `J` is real,
so a distinguisher tells some two neighbours apart. That gives a test for equations ⟨z, x⟩ = β modulo 2 in the solution x.
Draw a multiple v of `2 ^ i`, add it to the columns in z, and add β v to the target. A true equation leaves an even multiple
of v unexplained, which is hybrid `i + 1`. A false one leaves an odd multiple, which is hybrid `i`.

So the distinguisher predicts ⟨z, x⟩, and the Goldreich–Levin algorithm finds x modulo 2. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix GoldreichLevin
local prefix:max "#" => Fintype.card
local notation "F₂" => ZMod 2
variable {G N : Type} [AddCommGroup G] [Finite G] [Fintype N]

/-- The problem of finding the solution of a subset sum, modulo 2. -/
def findSolution (D : Law ((N → ℤ) × G)) : Search ((N → G) × G) (N → F₂) (N → F₂) := ⟨planted D, fun _ x answer => answer = x⟩

namespace SearchToDecision

/-! ## The hybrids -/

variable (G) in
/-- A uniform multiple of `2 ^ i`. -/
def multiples (i : ℕ) : Law G := (fun u => 2 ^ i • u) <$> unif G

/-- Next to a uniform multiple of `2 ^ (i + 1)`, an even multiple of `v` disappears, and an odd one fills digit `i`. -/
theorem multiples_step (i : ℕ) (k : ℤ) (F : G → ℝ) :
    ((multiples G i).ex fun v => (multiples G (i + 1)).ex fun u => F (u + k • v)) =
      (multiples G (if (k : F₂) = 0 then i + 1 else i)).ex F := by
  obtain ⟨m, d, hd, rfl⟩ : ∃ m d : ℤ, (d = 0 ∨ d = 1) ∧ k = 2 * m + d := ⟨k / 2, k % 2, by omega, by omega⟩
  have parity : ((2 * m + d : ℤ) : F₂) = d := by simp [CharTwo.two_eq_zero]
  have absorbed (v : G) : ((unif G).ex fun u => F (2 ^ (i + 1) • u + (2 * m + d) • 2 ^ i • v)) =
      (unif G).ex fun u => F (2 ^ (i + 1) • u + d • 2 ^ i • v) := by
    rw [← ex_unif_add (m • v) fun u => F (2 ^ (i + 1) • u + d • 2 ^ i • v)]
    exact ex_congr fun u => congrArg F (by module)
  rw [parity]
  simp only [multiples, ex_map, absorbed]
  rcases hd with rfl | rfl
  · simp
  · rw [ite_eq_right (by decide), ex_comm]
    refine (ex_congr fun u => ?_).trans (ex_const _ _)
    rw [← ex_add_unif (2 • u) fun v => F (2 ^ i • v)]
    exact ex_congr fun v => congrArg F (by module)

variable (D : Law ((N → ℤ) × G)) (A : (N → G) × G → Law Bool)

/-- The probability that `A` accepts hybrid `i`. -/
def hybrid (i : ℕ) : ℝ :=
  D.ex fun p => (multiples G i).ex fun u => (unif (N → G)).ex fun h => acc A (h, ∑ j, p.1 j • h j + p.2 + u)

theorem hybrid_zero : hybrid D A 0 = (noisyKnapsack D).random.ex (acc A) := by
  refine (ex_congr fun p => ?_).trans (ex_const _ _)
  show _ = (unif ((N → G) × G)).ex (acc A)
  rw [ex_comm, ex_unif_pair]
  refine ex_congr fun h => ?_
  simp only [multiples, ex_map, pow_zero, one_smul]
  exact ex_add_unif _ fun y => acc A (h, y)

theorem hybrid_top {J : ℕ} (hJ : ∀ x : G, 2 ^ J • x = 0) : hybrid D A J = (noisyKnapsack D).real.ex (acc A) := by
  simp only [hybrid, multiples, ex_map, hJ, add_zero, ex_const, noisyKnapsack, vsUniform, planted, ex_bind, ex_pure]
  exact ex_comm _ _ _

theorem adv_le_of_steps {J : ℕ} {δ : ℝ} (hJ : ∀ x : G, 2 ^ J • x = 0) (step : ∀ i, |hybrid D A (i + 1) - hybrid D A i| ≤ δ) :
    (noisyKnapsack D).adv A ≤ J * δ := by
  rw [Decision.adv_eq, ← hybrid_top D A hJ, ← hybrid_zero, abs_sub_comm]
  exact (dist_le_range_sum_of_dist_le (f := hybrid D A) J fun {i} _ => (abs_sub_comm ..).trans_le (step i)).trans_eq (by simp)

/-! ## The predictor -/

/-- Add `v` to `y` if the bit `b` is set. -/
def addIf (y : G) (b : F₂) (v : G) : G := if b = 0 then y else y + v

omit [Finite G] in
theorem addIf_eq (y : G) (b : F₂) (v : G) : addIf y b v = y + (b.val : ℤ) • v := by
  rcases (by decide : ∀ b : F₂, b = 0 ∨ b = 1) b with rfl | rfl
  · simp [addIf]
  · rw [addIf, ite_eq_right (by decide), show (((1 : F₂).val : ℕ) : ℤ) = 1 from rfl, one_smul]

/-- Change an instance according to the equation ⟨z, x⟩ = β. -/
def probe (i : ℕ) (given : (N → G) × G) (z : N → F₂) (β : F₂) : Law ((N → G) × G) := do
  let v ← multiples G i
  let u ← multiples G (i + 1)
  pure (fun j => addIf (given.1 j) (z j) v, addIf (given.2 + u) β v)

/-- **The test.** A true equation (`d = 0`) leads to hybrid `i + 1`, and a false one to hybrid `i`. -/
theorem probe_hybrid (i : ℕ) (z : N → F₂) (d : F₂) :
    ((planted D).ex fun p => (probe i p.1 z (z ⬝ᵥ p.2 + d)).ex (acc A)) = hybrid D A (if d = 0 then i + 1 else i) := by
  simp only [planted, probe, hybrid, ex_bind, ex_pure, addIf_eq]
  rw [ex_comm]
  refine ex_congr fun p => ?_
  generalize hβ : (z ⬝ᵥ fun j => (p.1 j : F₂)) + d = β
  have unexplained : (((β.val : ℤ) - ∑ j, p.1 j * (z j).val : ℤ) : F₂) = d := by
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hβ, dotProduct_comm]
    exact add_sub_cancel_left _ d
  rw [← unexplained, ← multiples_step, ex_comm]
  refine ex_congr fun v => ?_
  rw [ex_comm]
  refine ex_congr fun u => Eq.trans (ex_congr fun h => ?_) (ex_unif_add (fun j => ((z j).val : ℤ) • v) _)
  refine congrArg (acc A) (Prod.ext rfl ?_)
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, sub_smul, Finset.sum_smul, smul_smul]
  abel

/-- To predict ⟨z, x⟩, test a random value and keep it if `A` accepts. With `σ = 1` the predictor says the opposite, which suits a
distinguisher that prefers hybrid `i`. -/
def predict (i : ℕ) (σ : F₂) (given : (N → G) × G) (z : N → F₂) : Law F₂ := do
  let β ← unif F₂
  let changed ← probe i given z β
  let accepted ← A changed
  pure (σ + β + if accepted = true then 0 else 1)

/-- The predictor's edge is the gap between two hybrids. -/
theorem ex_correlation (i : ℕ) (σ : F₂) :
    ((planted D).ex fun p => correlation (predict A i σ p.1) p.2) = bitSign σ * (hybrid D A (i + 1) - hybrid D A i) := by
  have verdict (y) : ((A y).ex fun t => bitSign (if t = true then (0 : F₂) else 1)) = 2 * acc A y - 1 := by
    simp only [apply_ite bitSign, bitSign_zero, bitSign_one]
    rw [Law.ex_ite, acc]; ring
  have each (given : (N → G) × G) (z : N → F₂) (s : F₂) : ((predict A i σ given z).ex fun b => bitSign (b + s)) =
      bitSign σ * ((probe i given z (s + 0)).ex (acc A) - (probe i given z (s + 1)).ex (acc A)) := by
    rw [predict, ex_bind, ← ex_add_unif s, ex_unif_F2]
    simp only [ex_bind, ex_pure, bitSign_add, ex_mul_const, ex_const_mul, verdict, ex_sub, ex_const, bitSign_zero, bitSign_one]
    rcases bitSign_eq_or s with e | e <;> rw [e] <;> ring
  simp only [correlation, each]
  rw [ex_comm]
  simp only [ex_const_mul, ex_sub, probe_hybrid, ex_const, ite_true, one_ne_zero, ite_false]

/-- So a gap of more than `θ` lets the Goldreich–Levin algorithm find the solution. -/
theorem gap_le {d : ℕ} {θ : ℝ} (pos : 0 < θ) (many : 2 * #N < #(Subsets d) * θ ^ 2) (i : ℕ) (σ : F₂) :
    bitSign σ * (hybrid D A (i + 1) - hybrid D A i) ≤
      θ + 2 ^ (d + 1) * (findSolution D).adv fun given => learn d (predict A i σ given) := by
  have each (P : (N → F₂) → Law F₂) (x : N → F₂) : correlation P x ≤ θ + 2 ^ (d + 1) * (learn d P).pr (· = x) := by
    rcases le_total θ (correlation P x) with high | low
    · have one : correlation P x ≤ 1 :=
        (unif (N → F₂)).ex_le_const fun z => (P z).ex_le_const fun b => (le_abs_self _).trans (abs_bitSign (b + z ⬝ᵥ x)).le
      linarith [learn_succeeds pos many high]
    · exact low.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg zero_le_two _) (pr_nonneg _ _)))
  have average := (planted D).ex_mono fun p => each (predict A i σ p.1) p.2
  simpa only [ex_correlation, ex_add, ex_const, ex_const_mul, Search.adv, findSolution] using average

variable {A} in
theorem predict_prog {B : Prims} [Arith B F₂] [Layout G] {c T : ℕ} (adds : Adds G B c) (attack : Prog B A T) (i : ℕ) (σ : F₂) :
    Prog B (fun p : ((N → G) × G) × (N → F₂) => predict A i σ p.1 p.2) (T + 20 * (#N + 1) * (c + 1)) := by
  have size := adds.size
  have add : Fn B (fun p : G × F₂ × G => addIf p.1 p.2.1 p.2.2) (3 * c + 6) := by unfold addIf; wire [adds.add]; cost
  unfold predict probe; wire [attack, add, adds.add]; cost

end SearchToDecision

open SearchToDecision in
/-- **Lemma 7.3**, with c₀ = 40 and for a polynomial modulus `2 ^ J`. If the solution of a subset sum is hard to find, then the
subset sum is pseudorandom. The solution and the errors may have any joint law `D`. -/
theorem ProgramHard.pseudorandom [Subroutines] {Q J K : ℕ} [NeZero Q] {r : Type} [Fintype r] {D : Law ((N → ℤ) × (r → ZMod Q))}
    (h : ProgramHard (findSolution D).adv (K ^ 40)) (power : 2 ^ J = Q) (two : 2 ≤ K) (hQ : Q ≤ K) (hr : #r ≤ K) (hN : #N ≤ K) :
    ProgramHard (noisyKnapsack D).adv K := fun A attack => by
  have pos (a : ℕ) : 0 < K ^ a := Nat.pow_pos (by omega)
  have hJ : J ≤ K := Nat.lt_two_pow_self.le.trans (power ▸ hQ)
  -- About K ^ 9 votes are enough for the edge θ = 1 / K ^ 3.
  obtain ⟨d, enough, few⟩ : ∃ d, K ^ 9 < 2 ^ d ∧ 2 ^ (d + 1) ≤ K ^ 11 :=
    have := Nat.pow_log_le_self 2 (pos 9).ne'
    ⟨Nat.log 2 (K ^ 9) + 1, Nat.lt_pow_succ_log_self one_lt_two _, by rw [pow_succ 2, pow_succ 2]; poly⟩
  have votes := card_subsets (d := d)
  have hS : #(Subsets d) ≤ K ^ 11 := by omega
  have hd : d ≤ K ^ 11 := by have := Nat.lt_two_pow_self (n := d); omega
  have many : (2 * #N : ℝ) < #(Subsets d) * ((K ^ 3 : ℕ) : ℝ)⁻¹ ^ 2 := by
    have : 2 * #N * (K ^ 3) ^ 2 + 1 ≤ K ^ 9 := by poly
    rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos (Nat.cast_pos.2 (pos 3)) 2)]
    exact_mod_cast (by omega : 2 * #N * (K ^ 3) ^ 2 < #(Subsets d))
  -- With the attacker as its predictor, the algorithm is again an attacker. So it fails.
  have fails (i σ) : ((findSolution D).adv fun given => learn d (predict A i σ given)) ≤ ((K ^ 40 : ℕ) : ℝ)⁻¹ := by
    have : Within (gates (K ^ 40)) (attackOps (K ^ 40)) := .of_prims fun _ _ _ _ _ _ => .inl
    have := Gates.bits (L := K ^ 40) (by poly)
    have := Gates.arith (L := K ^ 40) Q (by poly) (by poly)
    exact h _ ((learn_prog (predict_prog (Adds.vec _ (ZMod Q) r) ((attackOps_mono (L := K ^ 40) (by poly)).lift attack) i σ)
      (majority_prog (L := K ^ 40) (by poly)).lift).le (by poly))
  have gap (i σ) : bitSign (σ : F₂) * (hybrid D A (i + 1) - hybrid D A i) ≤ 2 * ((K ^ 3 : ℕ) : ℝ)⁻¹ := by
    have small := mul_inv_le_inv (F := 2 ^ (d + 1)) (L := K ^ 40) (pos 3) (by poly)
    rw [Nat.cast_pow 2, Nat.cast_ofNat] at small
    linarith [gap_le D A (inv_pos.2 (Nat.cast_pos.2 (pos 3))) many i σ,
      mul_le_mul_of_nonneg_left (fails i σ) (pow_nonneg zero_le_two (d + 1))]
  have exponent (x : r → ZMod Q) : 2 ^ J • x = 0 := funext fun _ => by simp [power]
  refine (adv_le_of_steps D A (δ := 2 * ((K ^ 3 : ℕ) : ℝ)⁻¹) exponent fun i => ?_).trans ?_
  · have up := gap i 0
    have down := gap i 1
    rw [bitSign_zero] at up; rw [bitSign_one] at down
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
      mul_inv_le_inv (F := J * 2) (L := K ^ 3) (L' := K) (by omega) (by poly)

end DecodingToLWE
