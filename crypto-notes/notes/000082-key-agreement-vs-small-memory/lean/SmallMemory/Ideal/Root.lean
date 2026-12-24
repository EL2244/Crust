import SmallMemory.Ideal.Layouts
import SmallMemory.Ideal.Purification
import Shared.Probability.Concentration.Jensen

/-!
# Eve must touch the root (Lemma 6.4)

Eve's challenge is `K`. It is the key if the hash is programmed with the key `K`, and an independent string if the hash is
programmed with another key `K'`. These two oracles differ only at the valid input of the root, so the paths that do not touch the
root are the same for both.

The paper sums over the first query at which a path touches the root. Here the paths that touch it are taken all together, which
saves the factor `T`.
-/

noncomputable section
namespace SmallMemory
open Matrix Shared.Quantum
variable {n h : ℕ}

/-- On a level with a single row, two fillings give final states that differ only in the paths that touch this row. -/
theorem Program.sqrt_weight_sub_le {Work : Type} [Fintype Work] [DecidableEq Work] (P : Program (Input n) (Output n) Work)
    (L : Layout (Input n) (Output n) Unit) (J f f') (q : ℕ) (ψ) :
    √(weight (P.paths L J f 0 q {()} - P.paths L J f' 0 q {()}) ψ) ≤
      √(weight (touching (P.paths L J f 0 q) {()}) ψ) + √(weight (touching (P.paths L J f' 0 q) {()}) ψ) := by
  have untouched : P.paths L J f 0 q ∅ = P.paths L J f' 0 q ∅ := congrArg (P.run · 0 q) (by ext1; simp [Layout.oracle])
  have split (U : Finset Unit → P.Operator) : touching U {()} = U {()} - U ∅ := by
    simpa using touching_insert (U := U) (Finset.notMem_empty ())
  have : P.paths L J f 0 q {()} - P.paths L J f' 0 q {()} =
      touching (P.paths L J f 0 q) {()} - touching (P.paths L J f' 0 q) {()} := by
    rw [split, split, untouched, sub_sub_sub_cancel_right]
  simp only [this, weight_eq, Real.sqrt_sq (norm₂_nonneg _), map_sub, sub_mulVec, norm₂_sub_le]

variable (E : Eavesdropper (Input n) (Output n) (Transcript n h × Output n) Bool)

/-- How differently Eve behaves with the two oracles, for given secrets `ω` and a given value of the fixed data. -/
def Eavesdropper.gap (ω : IdealSecrets n h) (m : Messages n h) (J : Hash n) (c : Ciphertexts n h) (K K' : Output n) : ℝ :=
  |E.prob (programmed ω.secrets m c J K) (.ofParts m c, K) true - E.prob (programmed ω.secrets m c J K') (.ofParts m c, K) true|

/-- **Section 6.2.** Up to the factor of Lemma 6.2, we may fix all that Eve reads, and draw Bob's secrets afterwards. -/
theorem advantage_ideal_le_of_gap (hn : 40 ≤ n) (hh : 20 * h ≤ n) {δ : ℝ}
    (small : ∀ m J c K K', ((unif _).ex fun ω => E.gap ω m J c K K') ≤ δ) : E.advantage (ideal n h) ≤ 3 * δ := by
  let meanGap (ω m) :=
    (unif _).ex fun J => (unif _).ex fun c => (unif _).ex fun K => (unif _).ex fun K' => E.gap ω m J c K K'
  have nonneg (ω m) : 0 ≤ meanGap ω m := by
    iterate 4 refine Law.ex_nonneg _ _ fun _ => ?_
    exact abs_nonneg _
  calc E.advantage (ideal n h)
      ≤ (unif _).ex fun ω => (unif _).ex fun choices => meanGap ω (aliceMessages ω.secrets choices) := by
        rw [Eavesdropper.advantage, ex_ideal hn hh fun H τ K => E.prob H (τ, K) true,
          ex_ideal hn hh fun H τ _ => (unif _).ex fun K => E.prob H (τ, K) true]
        iterate 4 refine Law.abs_ex_sub_le _ fun _ => ?_
        rw [Law.ex_comm (unif (Output n)) (unif (Output n))]
        refine Law.abs_ex_sub_le _ fun K => ?_
        exact (Law.abs_ex_sub_le (unif (Output n)) fun K' => le_rfl).trans' (by rw [Law.ex_const])
    _ ≤ (unif _).ex fun ω => 3 * (unif _).ex (meanGap ω) := Law.ex_mono _ fun ω => ex_aliceMessages_le ω (nonneg ω)
    _ ≤ 3 * δ := by
      rw [Law.ex_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_three
      iterate 5 refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun _ => ?_)
      exact small _ _ _ _ _

/-- **Lemma 6.4.** Eve's advantage against the ideal protocol is bounded by the amplitude with which she touches the root. -/
theorem advantage_ideal_le (hn : 40 ≤ n) (hh : 20 * h ≤ n)
    (E : Eavesdropper (Input n) (Output n) (Transcript n h × Output n) Bool) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (rare : ∀ (P : Program (Input n) (Output n) E.Work) (tower : Tower n h) (J f),
      (tower.root.ex fun L => weight (touching (P.paths L J f 0 E.queries) {()}) (ket P.start)) ≤ ξ ^ 2) :
    E.advantage (ideal n h) ≤ 12 * ξ := by
  refine (advantage_ideal_le_of_gap E hn hh (δ := 4 * ξ) fun m J c K K' => ?_).trans_eq (by ring)
  -- Fix Eve's coins as well, so that she becomes a program.
  refine (Law.ex_mono _ fun ω => Law.abs_ex_sub_le E.coins fun _ => le_rfl).trans ?_
  refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun coins => ?_)
  obtain ⟨P, hP⟩ := E.exists_program (.ofParts m c, K) coins
  let amplitude (key : Output n) (ω : IdealSecrets n h) :=
    √(weight (touching (P.paths (ω.secrets.rootLayout m c) (fun x => some (J x)) (fun _ => key) 0 E.queries) {()}) (ket P.start))
  have small (key) : (unif _).ex (amplitude key) ≤ ξ := by
    have := rare P (.ofParts hn hh m c) (fun x => some (J x)) fun _ => key
    rw [Tower.root_ofParts, ex_law] at this
    exact (Law.jensen_sqrt _ fun _ _ => weight_nonneg _ _).trans ((Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq hξ))
  calc _ ≤ (unif _).ex fun ω => 2 * (amplitude K ω + amplitude K' ω) := by
        refine Law.ex_mono _ fun ω => (hP.abs_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        rw [← Secrets.oracle_rootLayout _ m c hn hh, ← Secrets.oracle_rootLayout _ m c hn hh]
        exact P.sqrt_weight_sub_le _ _ _ _ _ _
    _ ≤ 4 * ξ := by
      rw [Law.ex_const_mul, Law.ex_add]
      linarith [small K, small K']

end SmallMemory
