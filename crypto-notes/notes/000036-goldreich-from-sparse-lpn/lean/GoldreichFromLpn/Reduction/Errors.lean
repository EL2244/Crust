import GoldreichFromLpn.Definitions
import Shared.Complexity.Math.F2
import Shared.Probability.Basic
import Shared.Probability.Concentration.CountingEvents

/-!
# The readings, and their errors (Section 5.1)

A trial adds up labels as its reuse map prescribes, and so obtains a reading of each coordinate. The same sums of the
noise bits are the errors in the readings. They form a sum of error patterns, one for each wrong sample.

Equations have `k = s + 1` terms in all files of the reduction.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Finset

/-- Each coordinate has `k - 1` samples of its own, -/
abbrev Own (t s : ℕ) : Type := Fin t × Fin s

/-- and `k` new samples, which cancel the positions of a sample that it reuses. -/
abbrev New (t s : ℕ) : Type := Fin t × Fin (s + 1)

/-- The samples of one trial. Each coordinate needs only one of the two kinds, but we draw both. -/
abbrev Drawn (t s : ℕ) : Type := Own t s ⊕ New t s

/-- More than `r` of the noise bits are rarely 1. -/
theorem pr_many_errors_le (ι : Type) [Fintype ι] {η : ℝ} (nonneg : 0 ≤ η) (one : η ≤ 1) (r : ℕ) :
    ((bernoulliBits ι η).pr fun e => r < #{i | e i = 1}) ≤ (Fintype.card ι * η) ^ (r + 1) := by
  have bit : (bernoulliBit η).pr (· = 1) = η := (mass_bernoulliBit nonneg one 1).trans (ite_eq_left rfl)
  refine (Law.pr_le_card_le_pow_div_factorial (fun _ : ι => bernoulliBit η) univ (fun _ b => b = 1) (r + 1)).trans ?_
  rw [bit, sum_const, nsmul_eq_mul]
  exact div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))

namespace ReuseMap
variable {t s r : ℕ} [NeZero s] (φ : ReuseMap t s) {g : Str t → F2} {c : Str t} {η : ℝ}

/-- The sample that the coordinate `v` reuses, or any sample if it reuses none. -/
def source (v : Fin t) : Own t s := (φ.reuses v).getD (v, 0)

/-- The readings of the coordinates, computed from the labels `b`. -/
def read (b : Drawn t s → F2) : Str t := fun v =>
  if φ.reuses v = none then ∑ j, b (.inl (v, j)) else b (.inl (φ.source v)) + ∑ l, b (.inr (v, l))

theorem read_add (b e : Drawn t s → F2) : φ.read (b + e) = φ.read b + φ.read e := by
  ext v
  simp only [read, Pi.add_apply, sum_add_distrib]
  split_ifs <;> ring

theorem read_zero : φ.read 0 = 0 := funext fun v => by simp [read]

/-- One wrong sample adds an error pattern to the readings, unless the sample is not used. -/
theorem read_single (i : Drawn t s) : φ.read (Pi.single i 1) = 0 ∨ φ.IsPattern (φ.read (Pi.single i 1)) := by
  rcases i with ⟨u, j⟩ | ⟨u, l⟩
  · have flips (v : Fin t) : φ.read (Pi.single (.inl (u, j)) 1) v =
        (if φ.reuses u = none then (Pi.single u 1 : Str t) v else 0) + if φ.reuses v = some (u, j) then 1 else 0 := by
      rcases eq_or_ne v u with rfl | ne <;> cases h : φ.reuses v <;> simp [read, source, Pi.single_apply, *]
    by_cases own : φ.reuses u = none
    · refine .inr ?_
      convert IsPattern.own u j own
      exact funext fun v => by simp [flips, own]
    · exact .inl (funext fun v => by simp [flips, own, mt (φ.reuses_eq_none (v := v) (j := j)) own])
  · have flips : φ.read (Pi.single (.inr (u, l)) 1) = if φ.reuses u = none then 0 else Pi.single u 1 :=
      funext fun v => by
      rcases eq_or_ne v u with rfl | ne <;> split_ifs <;> simp [read, Pi.single_apply, *]
    rw [flips]
    split_ifs with own
    exacts [.inl rfl, .inr (.new u own)]

theorem exists_patterns (e : Drawn t s → F2) :
    ∃ l : List (Str t), l.length ≤ #{i | e i = 1} ∧ (∀ w ∈ l, φ.IsPattern w) ∧ l.sum = φ.read e := by
  suffices ∀ S : Finset (Drawn t s),
      ∃ l : List (Str t), l.length ≤ #S ∧ (∀ w ∈ l, φ.IsPattern w) ∧ l.sum = φ.read (∑ i ∈ S, Pi.single i 1) by
    convert this {i | e i = 1}
    exact funext fun i => by simpa [Pi.single_apply] using F2.eq_ite (e i)
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp [read_zero]⟩
  | insert i S new ih =>
    obtain ⟨l, short, patterns, sum⟩ := ih
    rw [sum_insert new, read_add, card_insert_of_notMem new, ← sum]
    rcases φ.read_single i with unused | pattern
    · exact ⟨l, Nat.le_succ_of_le short, patterns, by rw [unused, zero_add]⟩
    · exact ⟨_ :: l, Nat.succ_le_succ short, List.forall_mem_cons.2 ⟨pattern, patterns⟩, List.sum_cons⟩

/-- The row `Q_θ(c, ·)` of the paper's matrix: the string `c`, plus the errors of a trial at the noise rate `θ`. -/
def noisy (θ : ℝ) (c : Str t) : Law (Str t) := (bernoulliBits (Drawn t s) θ).map fun e => c + φ.read e

/-- **Equation (5.2).** It takes more than `r` wrong samples to change the value of `g`. -/
theorem Tolerates.pr_noisy_le {φ : ReuseMap t s} (h : φ.Tolerates r g c) (nonneg : 0 ≤ η) (one : η ≤ 1) :
    (φ.noisy η c).pr (g · ≠ g c) ≤ (Fintype.card (Drawn t s) * η) ^ (r + 1) := by
  refine le_trans (Law.pr_mono (bernoulliBits _ η) fun e changed => not_le.1 fun few => changed ?_)
    (pr_many_errors_le _ nonneg one r)
  obtain ⟨l, short, patterns, sum⟩ := φ.exists_patterns e
  simpa only [sum] using h l (short.trans few) patterns

/-- Most trials have no error at all. -/
theorem pr_noisy_ne_le (nonneg : 0 ≤ η) (one : η ≤ 1) : (φ.noisy η c).pr (· ≠ c) ≤ Fintype.card (Drawn t s) * η := by
  refine le_trans (Law.pr_mono (bernoulliBits _ η) fun e changed => not_le.1 fun few => changed ?_)
    ((pr_many_errors_le _ nonneg one 0).trans_eq (pow_one _))
  obtain ⟨l, short, -, sum⟩ := φ.exists_patterns e
  simp [← sum, List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (short.trans few))]

/-- The error patterns span all strings, so at the noise rate 1/2 the errors are uniform. -/
theorem noisy_half : φ.noisy (1 / 2) c = unif (Str t) := by
  have onto : Function.Surjective φ.read := fun w =>
    let own (u : Own t s) : F2 := if u.2 = 0 then w u.1 else 0
    ⟨Sum.elim own fun q => if q.2 = 0 then own (φ.source q.1) + w q.1 else 0, funext fun v => by
      simp only [read, Sum.elim_inl, Sum.elim_inr, sum_ite_eq', mem_univ, ite_true, add_add_cancel_left]
      simp [own]⟩
  rw [noisy, bernoulli_half]
  exact (law_comp (law_of_surjective (AddMonoidHom.mk' φ.read φ.read_add) onto) (c + ·)).trans (law_add_left c)

end ReuseMap
end GoldreichFromLpn
