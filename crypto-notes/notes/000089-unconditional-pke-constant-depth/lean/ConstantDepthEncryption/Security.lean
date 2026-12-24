import ConstantDepthEncryption.Scheme
import ConstantDepthEncryption.Security.AffineLeaves
import ConstantDepthEncryption.Security.LowDegree

/-!
# Security of the basic scheme (Section 7)

An eavesdropper gives a test of whether the root of the key tree is 1: encrypt a bit under the key in question, and see whether
she reads it. But no shallow circuit can test the root, because a prover can put `ω ^ |v|` there while keeping the leaves affine
in `v`, and the circuit would then count modulo the order of `ω`.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset Module

variable {F : Type} [Field F] [Fintype F] {p h C R d : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {I : Fin (h + 1) ↪ F}
  {L : List (Level F)}

/-- The probability that a test accepts the public key of a random tree whose root has the value `a`. -/
def acceptsRoot (L : List (Level F)) (test : (Path L → Bool) → Bool) (a : F) : ℝ :=
  (unif (KeyTree L)).pr fun T => test (publicKey L a T) = true

/-- **No shallow circuit can test the root.** If the root is `ω ^ |v|`, its answer says almost nothing about `|v|` modulo `q`. -/
theorem root_cannot_be_tested (rules : L.map Level.toRule = phases I C) (ω : F) {test : (Path L → Bool) → Bool} (pos : 0 < R)
    (small : HasCircuit (.andOrMod p) test (2 ^ R) d) :
    (correlation (hardModulus p) fun v : (Fin C → Fin (h + 1)) → Bool => acceptsRoot L test (ω ^ #{i | v i})) ≤
      circuitCorrelation p ((h + 1) ^ C) (finrank (ZMod p) F * (p - 1)) d R := by
  classical
  obtain ⟨prover, uniform, affine⟩ := affine_leaves I rules ω
  have byProver v : acceptsRoot L test (ω ^ #{i | v i}) =
      prover.ex fun T => if test (publicKey L (ω ^ #{i | v i}) (T v)) then 1 else 0 := by
    rw [acceptsRoot, ← uniform v, Law.pr_map, Law.pr_eq]
  simp only [byProver]
  -- A bit of the public key compares a leaf with a constant.
  refine correlation_mean_le prover fun T mem => (circuit_cannot_count pos small fun ⟨u, j⟩ => ?_).trans_eq
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  convert degreeModLE_eq_const (p := p) (affine T mem (leafOf L u)) (claimed L 1 u) using 2 with v
  exact toBits_bool _ j

/-- **Proposition 7.4.** However many encryptions of the bit she sees, the advantage of a circuit of AC⁰[p] of depth `d` with
`2 ^ R` gates is at most `4 p ε(k, D) + 8 / 4 ^ R`. -/
theorem basic_scheme_secure (rules : L.map Level.toRule = phases I C) (hα : ∀ l ∈ L, l.α ∈ Set.Ioc 0 (1 / 2)) {ω : F}
    (order : IsPrimitiveRoot ω (hardModulus p)) (m : ℕ) (pos : 0 < R) :
    Secure (basicScheme L m) (.andOrMod p) (2 ^ R) d
      (4 * p * correlationBound p ((h + 1) ^ C) (finrank (ZMod p) F * (p - 1) * (3 * (p - 1) * R) ^ d) + 8 / 4 ^ R) := by
  intro eve small
  -- The probability that Eve accepts encryptions of `b` under a key with the root `a`.
  let accepts (a : F) (b : Bool) : ℝ := (unif (KeyTree L)).ex fun T =>
    ((encrypt L (publicKey L a T) b).iid (Fin m)).pr fun c => eve (publicKey L a T, c) = true
  -- Once Bob's coins are fixed, encrypting takes no gates. So running Eve is a shallow test of the root.
  have blind (b : Bool) : (correlation (hardModulus p) fun v : (Fin C → Fin (h + 1)) → Bool => accepts (ω ^ #{i | v i}) b) ≤
      circuitCorrelation p ((h + 1) ^ C) (finrank (ZMod p) F * (p - 1)) d R := by
    have asTest a : accepts a b = ((prepare L).iid (Fin m)).ex fun X =>
        acceptsRoot L (fun pk => eve (pk, fun ρ => ciphertext L pk b (X ρ))) a := by
      simp only [accepts, encrypt, Law.iid, Law.pi_map]
      exact Law.ex_comm _ (Law.pi _) _
    simp only [asTest]
    refine correlation_mean_le _ fun X _ => root_cannot_be_tested rules ω pos
      (small.comp_wiring _ (.prodMk .id (.pi fun ρ => .pi fun u => ?_)))
    change IsProj fun pk : Path L → Bool => pk u && share L b (X ρ) u
    cases share L b (X ρ) u <;> simp only [Bool.and_false, Bool.and_true] <;> fun_prop
  -- Eve has her advantage when the root is 1, and none under the lossy keys.
  have gap (k : ℕ) : accepts (ω ^ k) true - accepts (ω ^ k) false =
      if hardModulus p ∣ k then accepts 1 true - accepts 1 false else 0 := by
    split_ifs with dvd
    · rw [(order.pow_eq_one_iff_dvd k).2 dvd]
    · simp only [accepts, lossy_keys L hα (mt (order.pow_eq_one_iff_dvd k).1 dvd), sub_self]
  have uncorrelated := (correlation_sub_le _ _).trans (add_le_add (blind true) (blind false))
  simp only [gap] at uncorrelated
  calc |accepts 1 true - accepts 1 false|
      ≤ 4 * _ := abs_le_four_mul_correlation (ι := Fin C → Fin (h + 1)) (hardModulus_eq p) _
    _ ≤ 4 * _ := mul_le_mul_of_nonneg_left uncorrelated (by norm_num)
    _ = _ := by unfold circuitCorrelation; ring

end ConstantDepthEncryption
