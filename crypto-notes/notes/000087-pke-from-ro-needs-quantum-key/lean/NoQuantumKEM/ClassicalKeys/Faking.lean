import NoQuantumKEM.Background.Agreement
import NoQuantumKEM.ClassicalKeys.Unread
import NoQuantumKEM.Definitions.Variants
import NoQuantumKEM.Reading.Simulation

/-!
# Faking a classical key

Steps 3 and 4 of the proof of Theorem 12.1. Eve samples a secret key and its table from their distribution given her
view, and decrypts with the oracle patched by that table. Her sample is distributed as the real pair is, so all that
separates her from Alice is which tables are patched into which oracles.
-/

noncomputable section
namespace NoQuantumKEM.ClassicalKeyKEM
open Shared.Quantum

variable {X Y : Register} [AddCommGroup Y] (M : ClassicalKeyKEM X Y) (t : TwoTrees X Y M.PublicKey M.SecretKey)
  {n : ℕ} {δ : ℝ}

/-- The probability of agreement when `enc` has the oracle `G` and `dec` has the oracle `G'`. -/
def decrypts (pk : M.PublicKey) (sk : M.SecretKey) (G G' : X → Y) : ℝ :=
  agreement ((M.enc pk).run (standardOracle G) 1) ((M.dec sk).run (standardOracle G'))

/-- **Step 3.** What Eve does with the ciphertext, if her view is `v`. -/
def fake (v : M.PublicKey × Table X Y) (H : X → Y) (c : Op M.Ciphertext) : Op M.Key :=
  averageState ((joint M.keys).cond (t.view · = v)) fun ω =>
    (M.dec ω.1.2).run (standardOracle (reprogram (t.secretTable ω) H)) c

/-- The probability that this gives her Bob's key. -/
def fakeSuccess (v : M.PublicKey × Table X Y) (H : X → Y) : ℝ :=
  agreement ((M.enc v.1).run (standardOracle H) 1) (M.fake t v H)

/-- If the oracle is a uniform extension of Eve's table, then the real secret key and its table can stand in for her
sample. -/
theorem ex_fakeSuccess_eq :
    (joint M.keys).ex (fun ω => (unif (X → Y)).ex fun U => M.fakeSuccess t (t.view ω) (reprogram (t.view ω).2 U)) =
      (joint M.keys).ex fun ω => (unif (X → Y)).ex fun U =>
        M.decrypts ω.1.1 ω.1.2 (reprogram (t.view ω).2 U) (reprogram (t.secretTable ω) U) := by
  have resample := (joint M.keys).ex_ex_cond t.view fun v ω => (unif (X → Y)).ex fun U =>
    M.decrypts v.1 ω.1.2 (reprogram v.2 U) (reprogram (t.secretTable ω) (reprogram v.2 U))
  simp only [Law.ex_map, TwoTrees.reprogram_secretTable_view] at resample
  refine Eq.trans (Law.ex_congr _ fun ω => ?_) resample
  unfold fakeSuccess fake
  simp only [agreement_averageState, decrypts]
  exact Law.ex_comm ..

variable {M} (queries : ∀ pk sk, (M.enc pk).queries + (M.dec sk).queries ≤ n)
include queries

theorem costs_fake (v : M.PublicKey × Table X Y) : Costs (M.fake t v) (n - (M.enc v.1).queries) := by
  unfold fake
  refine Costs.mix _ fun ω => ?_
  exact ((costs_run (M.dec ω.1.2)).reprogram (t.secretTable ω)).mono (Nat.le_sub_of_add_le' (queries _ _))

theorem isAcceptance_fakeSuccess (v : M.PublicKey × Table X Y) : IsAcceptance (M.fakeSuccess t v) n :=
  (isAcceptance_agreement (stateCosts_run (M.enc v.1)) (costs_fake t queries v)).mono
    (by have := queries v.1 Classical.ofNonempty; omega)

/-- **Step 4.** Eve succeeds nearly as often as Alice. -/
theorem completeness_le_fakeSuccess (hn : 1 ≤ n) (hδ : 0 ≤ δ) (uniform : LooksUniform M.keys t.alice n (4 * δ))
    (hidden : t.Unguessable M.keys (δ ^ 2 / n ^ 2)) :
    M.completeness - 12 * δ ≤ (joint M.keys).ex fun ω => M.fakeSuccess t (t.view ω) ω.2 := by
  -- For Alice and for Eve, the real oracle is as good as a uniform extension of Alice's table.
  have alice : |M.completeness - (joint M.keys).ex fun ω => (unif (X → Y)).ex fun U =>
      M.decrypts ω.1.1 ω.1.2 (reprogram (t.secretTable ω) U) (reprogram (t.secretTable ω) U)| ≤ 4 * δ :=
    uniform (fun z _ H => M.decrypts z.1 z.2 H H) fun z _ =>
      (isAcceptance_agreement (stateCosts_run (M.enc z.1)) (costs_run (M.dec z.2))).mono (queries _ _)
  have eve : |(joint M.keys).ex (fun ω => M.fakeSuccess t (t.view ω) ω.2) - (joint M.keys).ex fun ω =>
      (unif (X → Y)).ex fun U => M.fakeSuccess t (t.view ω) (reprogram (t.secretTable ω) U)| ≤ 4 * δ := by
    have known (z : M.PublicKey × M.SecretKey) := ((determines_leaf (t.eve z.1)).of_refines (t.refines z)).resample
    simpa only [known, TwoTrees.view, TwoTrees.secretTable] using
      uniform (fun z D => M.fakeSuccess t (z.1, leaf (t.eve z.1) (reprogram D 0))) fun _ _ =>
        isAcceptance_fakeSuccess t queries _
  -- Bob and Eve do not notice if the unread part of Alice's table is taken out.
  choose w weights close using fun v => (isAcceptance_fakeSuccess t queries v).exists_weights
  have unpatched := hidden.hybrid hn hδ weights fun ω U => close (t.view ω) _ _
  rw [M.ex_fakeSuccess_eq t] at unpatched
  -- Nor does Bob notice if the table that is used for decryption is put in.
  choose w' weights' close' using fun v : M.PublicKey × Table X Y =>
    ((stateCosts_run (M.enc v.1)).mono (Nat.le_of_add_right_le (queries v.1 Classical.ofNonempty))).exists_weights
  have patched := hidden.hybrid hn hδ weights'
    (F := fun ω U => M.decrypts ω.1.1 ω.1.2 (reprogram (t.view ω).2 U) (reprogram (t.secretTable ω) U))
    (F' := fun ω U => M.decrypts ω.1.1 ω.1.2 (reprogram (t.secretTable ω) U) (reprogram (t.secretTable ω) U))
    fun ω U => (abs_agreement_sub_le ((stateCosts_run _).isDensity _) ((stateCosts_run _).isDensity _)
      ((costs_run _).isChannel _)).trans (close' (t.view ω) _ _)
  linarith [(abs_le.1 alice).2, (abs_le.1 patched).1, (abs_le.1 unpatched).2, (abs_le.1 eve).1]

end NoQuantumKEM.ClassicalKeyKEM
