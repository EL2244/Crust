import Shared.Cryptography.Asymptotics
import OneQuantumParty.Separation.Adversary
import OneQuantumParty.Separation.OneWay

/-!
# Choosing one table

The paper draws each table at random, conditioned on Eve's success, and ends with the Borel–Cantelli lemma. We pick the
tables one after another instead. By Markov's inequality, some table on which Eve succeeds is also not much worse than
average for the reduction, both on the lengths that this table serves and on those just below, from which it can be
queried.
-/

noncomputable section
namespace OneQuantumParty.Separation
open Filter Finset Shared Cryptography
variable {P : ProtocolFamily} {R : P.Reduction}

/-! ## Markov's inequality, twice -/

section
variable {α : Type} {μ : Law α} {φ ψ : α → ℝ} {k : ℝ}

theorem pr_mul_ex_lt_le (hφ : ∀ a, 0 ≤ φ a) (hk : 0 < k) : (μ.pr fun a => k * μ.ex φ < φ a) ≤ 1 / k := by
  rcases (μ.ex_nonneg φ hφ).eq_or_lt with zero | pos
  · rw [Law.pr_eq_zero_iff.2 fun a ha => by simp [← zero, (μ.ex_eq_zero_iff hφ).1 zero.symm a ha]]
    positivity
  · exact (μ.pr_gt_le hφ (mul_pos hk pos)).trans_eq (by field_simp)

/-- An event of probability `1 / k` has an outcome at which two given variables are at most `3 k` times their means. -/
theorem exists_typical {good : α → Prop} (hk : 0 < k) (often : 1 / k ≤ μ.pr good) (hφ : ∀ a, 0 ≤ φ a)
    (hψ : ∀ a, 0 ≤ ψ a) : ∃ a, good a ∧ φ a ≤ 3 * k * μ.ex φ ∧ ψ a ≤ 3 * k * μ.ex ψ := by
  have h3 : 0 < 3 * k := by positivity
  have rare : (μ.pr fun a => 3 * k * μ.ex φ < φ a ∨ 3 * k * μ.ex ψ < ψ a) < μ.pr good := by
    refine (μ.pr_or_le _ _).trans_lt ?_
    linarith [pr_mul_ex_lt_le (μ := μ) hφ h3, pr_mul_ex_lt_le (μ := μ) hψ h3, one_div_pos.2 h3,
      show 1 / k = 3 * (1 / (3 * k)) by field_simp]
  obtain ⟨a, -, ha, typical⟩ := μ.exists_of_pr_lt rare
  exact ⟨a, ha, by simpa only [not_or, not_lt] using typical⟩

end

/-! ## The spacing of the tables -/

/-- The spacing (11.1). The table on `m` bits serves the lengths from `m` up to `next m`, and the adversary uses it
to break the protocol for the security parameter `κ m`. -/
structure Spacing (R : P.Reduction) where
  κ : ℕ → ℕ
  next : ℕ → ℕ
  next_poly : PolyBounded next
  le_κ : ∀ m, m ≤ κ m
  κ_lt : ∀ m, κ m < next m
  /-- On shorter inputs, the reduction cannot ask the adversary about `κ m`. -/
  reduction_lt : ∀ m, ∀ ℓ < m, R.size ℓ < κ m
  /-- The protocol for `κ m` cannot query the next table. -/
  protocol_lt : ∀ m, P.size (κ m) < next m

theorem nonempty_spacing (R : P.Reduction) : Nonempty (Spacing R) := by
  obtain ⟨s, poly, mono, le⟩ := R.size_poly.exists_monotone
  have := P.size_poly
  exact ⟨{
    κ m := m + s m + 1
    next m := m + s m + P.size (m + s m + 1) + 2
    next_poly := by fun_prop
    le_κ m := by omega
    κ_lt m := by omega
    reduction_lt m ℓ h := by have := (le ℓ).trans (mono h.le); omega
    protocol_lt m := by omega }⟩

namespace Spacing
variable (S : Spacing R) {m T : ℕ}

theorem κ_poly : PolyBounded S.κ := S.next_poly.mono fun m => (S.κ_lt m).le

/-- The reduction's success probability, summed over the lengths that the table on `m` bits serves. -/
def risk (m : ℕ) (f : LengthPreserving) (A : P.Adversary) : ℝ := ∑ ℓ ∈ Ico m (S.next m), R.inverts f A ℓ

/-- The same, on average over the next table, which is still to be chosen. -/
def meanRisk (m : ℕ) (f : LengthPreserving) (A : P.Adversary) : ℝ :=
  (unif (Table (S.next m))).ex fun H => S.risk m (splice f H) A

theorem risk_nonneg (m : ℕ) (f : LengthPreserving) (A : P.Adversary) : 0 ≤ S.risk m f A :=
  sum_nonneg fun ℓ _ => inverts_nonneg R f A ℓ

/-- For a random table, and an adversary who makes few queries to it, the risk is exponentially small. -/
theorem ex_meanRisk_le (f : LengthPreserving) {A : Table m → P.Adversary} (cheap : ∀ κ t, HasQueries (A · κ t) T) :
    ((unif (Table m)).ex fun H => S.meanRisk m (splice f H) (A H)) ≤
      (2 * S.next m * (4 * (T + 1) * S.κ (S.next m) + 1) ^ 2 : ℕ) * (1 / 2 ^ m) := by
  simp only [meanRisk, risk]
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun H' => ?_
  have each (ℓ) (hℓ : ℓ ∈ Ico m (S.next m)) :
      ((unif (Table m)).ex fun H => R.inverts (splice (splice f H) H') (A H) ℓ) ≤
        2 * (4 * (T + 1 : ℕ) * S.κ (S.next m) + 1) ^ 2 / 2 ^ m := by
    obtain ⟨long, short⟩ := mem_Ico.1 hℓ
    have cheap_f (k) (x : Str k) : HasQueries (fun H : Table m => splice (splice f H) H' k x) 1 :=
      (hasQueries_splice f x).map fun y => if k < S.next m then y else _
    refine (ex_inverts_le R (fun k x => (cheap_f k x).mono (Nat.le_add_left 1 T))
      (fun κ t => (cheap κ t).mono T.le_succ) long fun H x => ?_).trans ?_
    · rw [splice_of_lt _ _ short, splice_of_le _ _ long]
    · gcongr
      exact_mod_cast (S.reduction_lt _ ℓ short).le
  have lengths : ((Ico m (S.next m)).card : ℝ) ≤ S.next m := by
    exact_mod_cast (Nat.card_Ico ..).trans_le (Nat.sub_le ..)
  rw [Law.ex_sum]
  refine (sum_le_sum each).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right lengths (by positivity)).trans_eq (by push_cast; ring)

/-- One stage. The table on `m` bits is in place in `f`. Now the next table `H` is added, and with it a guessing
function `g` for the adversary. -/
structure IsStage (c' : ℕ → ℝ) (loss : ℕ → ℕ) (ε : ℕ → ℝ) (m : ℕ) (f : LengthPreserving) (A : P.Adversary)
    (H : Table (S.next m)) (g : List (Str (P.size (S.κ (S.next m)))) → Str (P.size (S.κ (S.next m)))) : Prop where
  /-- The adversary succeeds for the new security parameter. -/
  wins : c' (S.κ (S.next m)) ≤ guesses P (splice f H) (S.κ (S.next m)) g
  /-- On the lengths of the old table, the risk comes out not far above its mean. -/
  settles : S.risk m (splice f H) A ≤ loss m * S.meanRisk m f A
  /-- On the lengths of the new table, the mean risk is small. -/
  safe : S.meanRisk (S.next m) (splice f H) (Function.update A _ g) ≤ ε (S.next m)

/-- From some length on, every stage can be carried out, with a polynomial loss and a negligible mean risk. -/
theorem eventually_exists_stage {c' : ℕ → ℝ} {T N : ℕ → ℕ} (hT : PolyBounded T) (hN : PolyBounded N)
    (broken : ∀ᶠ κ in atTop, 1 ≤ N κ ∧ ∀ m, 1 ≤ m → m ≤ κ → OftenBroken P κ m (c' κ) (T κ) (N κ)) :
    ∃ loss ε, PolyBounded loss ∧ Negligible ε ∧ ∀ᶠ m in atTop, ∀ f A, ∃ H g, S.IsStage c' loss ε m f A H g := by
  have := S.next_poly
  have := S.κ_poly
  have small := (Negligible.inv_two_pow.poly_mul
    (m := fun m => 2 * S.next m * (4 * (T (S.κ m) + 1) * S.κ (S.next m) + 1) ^ 2) (by fun_prop)).poly_mul
    (m := fun m => 3 * N (S.κ m)) (by fun_prop)
  obtain ⟨m₀, broken⟩ := eventually_atTop.1 broken
  refine ⟨fun m => 3 * N (S.κ (S.next m)), _, by fun_prop, small, eventually_atTop.2 ⟨m₀, fun m large f A => ?_⟩⟩
  have grows : m < S.next m := (S.le_κ m).trans_lt (S.κ_lt m)
  obtain ⟨pos, broken⟩ := broken _ (large.trans (grows.le.trans (S.le_κ _)))
  obtain ⟨eve, few, often⟩ := broken (S.next m) (by omega) (S.le_κ _) f
  let A' (H : Table (S.next m)) : P.Adversary := Function.update A _ fun t => (eve t).run H
  have cheap (κ t) : HasQueries (A' · κ t) (T (S.κ (S.next m))) := by
    rcases eq_or_ne κ (S.κ (S.next m)) with rfl | other
    · simpa only [A', Function.update_self] using (few t).hasQueries
    · simpa only [A', Function.update_of_ne other] using HasQueries.const _
  obtain ⟨H, wins, settles, safe⟩ := exists_typical (Nat.cast_pos.2 pos) often
    (fun H => S.risk_nonneg m (splice f H) A) (ψ := fun H => S.meanRisk (S.next m) (splice f H) (A' H))
    fun H => Law.ex_nonneg _ _ fun _ => S.risk_nonneg ..
  refine ⟨H, _, wins, by exact_mod_cast settles, safe.trans ?_⟩
  rw [Nat.cast_mul 3, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (S.ex_meanRisk_le f cheap) (by positivity)

end Spacing
end OneQuantumParty.Separation
