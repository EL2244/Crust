import KeysThatCompose.Background.Groups
import Shared.Algebra.Groups.Alternating

/-!
# Tampering with a known pair (Section 2.3)

A plaintext is a random encryption of the public block `x`. Eve is shown two known pairs and says whether their keys are
equal. We take two pairs under an unknown key `g` and tamper with the second, encrypting its plaintext under one key of
our choice and its ciphertext under another. Because keys compose, the result is again a known pair, and its key is `g`
with our keys on either side.
-/

noncomputable section
namespace KeysThatCompose.Comparing
open Complexity Cryptography

variable {G X : Type} [Group G] [Finite G] [MulAction G X] (x : X) (Eve : (Fin 2 → X × X) → F2)

/-! ## The idea -/

/-- The encryption of a random plaintext is a random plaintext. -/
theorem ex_smul (g : G) (f : X → ℝ) : ((randomEncryption G x).ex fun y => f (g • y)) = (randomEncryption G x).ex f := by
  simpa only [randomEncryption, ex_law, mul_smul] using ex_unif_comp (law_mul_left g) fun h => f (h • x)

/-- A known pair under `g` that is tampered with by `ρ` and `σ` is a known pair under `σ * g * ρ⁻¹`. -/
theorem tampered_pair (g ρ σ : G) : ((randomEncryption G x).map fun y => (ρ • y, σ • g • y)) =
    (randomEncryption G x).map fun y => (y, (σ * g * ρ⁻¹) • y) :=
  Law.ext' fun φ => by
    simpa only [Law.ex_map, mul_smul, inv_smul_smul] using ex_smul x ρ fun y => φ (y, (σ * g * ρ⁻¹) • y)

open Equiv.Perm in
/-- **The two cycles cancel exactly when** the second rotates the same three letters back, at the places where `g` has
put them (Figure 1). -/
theorem cycles_cancel_iff {n : ℕ} (g σ : Key n) (i j k : Fin n) :
    σ * g * (threeCycle i j k)⁻¹ = g ↔ σ = threeCycle (g i) (g j) (g k) := by
  rw [← conj_threeCycle, mul_inv_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]

/-! ## An Eve who is only slightly better than chance -/

variable (G) in
/-- Eve's verdict on two pairs, after both plaintexts are encrypted under one random key and both ciphertexts under
another. This wipes out everything about the keys of the pairs except how they differ. -/
def verdict (first second : X × X) : Law F2 :=
  (unif G).bind fun s => law fun k : G => Eve ![(s • first.1, k • first.2), (s • second.1, k • second.2)]

/-- The probability that she accepts two known pairs whose keys differ by `o`. The paper calls it φ. -/
def acceptance (o : G) : ℝ :=
  (randomEncryption G x).ex fun y => (randomEncryption G x).ex fun y' => (verdict G Eve (y, y) (y', o • y')).pr (· = 1)

/-- Her verdict after the second pair is tampered with. -/
def tampered (v σ : G) (pairs : Fin 2 → X × X) : Law F2 :=
  verdict G Eve (pairs 0) (v⁻¹ • (pairs 1).1, σ • (pairs 1).2)

theorem acceptance_nonneg (o : G) : 0 ≤ acceptance x Eve o :=
  Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..

theorem acceptance_le_one (o : G) : acceptance x Eve o ≤ 1 :=
  Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one ..

theorem ex_iid_two {Y : Type} (ν : Law Y) (f : (Fin 2 → Y) → ℝ) :
    (ν.iid (Fin 2)).ex f = ν.ex fun y => ν.ex fun y' => f ![y, y'] := by
  rw [Law.iid, Law.pi_finCons, Law.pi_finCons, Law.pi_of_isEmpty _ ![]]
  rfl

theorem verdict_smul (s k : G) (y c y' c' : X) :
    verdict G Eve (s • y, k • c) (s • y', k • c') = verdict G Eve (y, c) (y', c') := by
  conv_rhs => rw [verdict, ← law_mul_right s, law_bind]
  refine Law.bind_congr _ fun s' => ?_
  conv_rhs => rw [← law_comp (law_mul_right k)]
  simp only [mul_smul]

/-- Renaming the letters makes no difference to her. -/
theorem acceptance_conj (h o : G) : acceptance x Eve (h * o * h⁻¹) = acceptance x Eve o := by
  rw [acceptance, ← ex_smul x h]
  refine (randomEncryption G x).ex_congr fun y => ?_
  rw [← ex_smul x h]
  simp only [mul_smul, inv_smul_smul, verdict_smul]

/-- **The test.** What Eve says about tampered pairs depends on where the key `g` has put the letters of `σ`. -/
theorem ex_tampered (g v σ : G) :
    ((knownPairs (randomEncryption G x) 2 g).ex fun pairs => (tampered Eve v σ pairs).pr (· = 1)) =
      acceptance x Eve (g⁻¹ * σ * g * v) := by
  rw [knownPairs, ex_iid_two]
  refine (randomEncryption G x).ex_congr fun y => ?_
  refine (congrArg (·.ex fun pair => (verdict G Eve (y, g • y) pair).pr (· = 1)) (tampered_pair x g v⁻¹ σ)).trans
    ((randomEncryption G x).ex_congr fun y' => ?_)
  conv_rhs => rw [← verdict_smul Eve 1 g]
  simp [mul_smul]

/-- Her acceptance for equal keys is `φ 1`, and for independent keys it is the mean of `φ`. -/
theorem advantage_eq :
    ((unif G).bind (knownPairs (randomEncryption G x) 2)).pr (Eve · = 1) -
        (((randomEncryption G x).bind fun y => law fun g : G => (y, g • y)).iid (Fin 2)).pr (Eve · = 1) =
      acceptance x Eve (1 : G) - (unif G).ex (acceptance x Eve) := by
  let accepts (k k' : G) (y y' : X) : ℝ := if Eve ![(y, k • y), (y', k' • y')] = 1 then 1 else 0
  let underKeys (k k' : G) : ℝ := (randomEncryption G x).ex fun y => (randomEncryption G x).ex (accepts k k' y)
  have keys (o : G) :
      acceptance x Eve o = (unif G).ex fun s => (unif G).ex fun k => underKeys (k * s⁻¹) (k * o * s⁻¹) := by
    simp only [acceptance, verdict, Law.pr_eq, Law.ex_bind, ex_law, Law.ex_comm (randomEncryption G x) (unif G)]
    refine Law.ex_congr _ fun s => Law.ex_congr _ fun k => Eq.trans (Law.ex_congr _ fun y => ?_) (ex_smul x s _)
    exact Eq.trans (Law.ex_congr _ fun y' => by simp [accepts, mul_smul]) (ex_smul x s _)
  have right (s : G) (f : G → ℝ) := ex_unif_comp (law_mul_right s) f
  congr 1
  · simp only [keys, mul_one, right _ fun k => underKeys k k, Law.ex_const, Law.pr_eq, Law.ex_bind, knownPairs,
      ex_iid_two]
    rfl
  · have mean (s k : G) :
        ((unif G).ex fun o => underKeys (k * s⁻¹) (k * o * s⁻¹)) = (unif G).ex (underKeys (k * s⁻¹)) :=
      (ex_unif_comp (law_mul_left k) _).trans (right s⁻¹ (underKeys (k * s⁻¹)))
    rw [Law.ex_congr _ keys, Law.ex_comm, Law.ex_congr _ fun s => Law.ex_comm ..]
    simp only [mean, right _ fun k => (unif G).ex (underKeys k), Law.ex_const, Law.pr_eq, ex_iid_two, Law.ex_bind,
      ex_law, Law.ex_comm (randomEncryption G x) (unif G)]
    rfl

/-- So a circuit that compares keys accepts some difference of keys more often, or less often, than no difference. -/
theorem exists_noticed [Bits X] {S : ℕ} {ε : ℝ} (compares : ¬ResistsComparison G (randomEncryption G x) S ε) :
    ∃ Eve, HasCirc Eve S ∧ ∃ o : G, ε < |acceptance x Eve o - acceptance x Eve (1 : G)| := by
  contrapose! compares
  intro Eve small
  rw [advantage_eq, abs_sub_comm]
  exact Law.abs_ex_sub_const_le _ (compares Eve small)

end KeysThatCompose.Comparing
