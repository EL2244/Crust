import PermutablePRP.Sampler.Factorials
import PermutablePRP.Sampler.Mode

/-!
# Sampling from the hypergeometric distribution (Lemma 7.1)

The margins may be exponentially large. A table is determined by its top left entry, whose distribution is unimodal
(`Sampler/Mode`), so rejection sampling around the mode needs only polynomially many trials (`Sampler/Rejection`). A trial has
to know a probability to many places. Its logarithm is a signed sum of nine logarithms of factorials, and these can be
computed in polynomial time (`Sampler/Factorials`).
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography

namespace Sampling
variable {α : Type} {e : α → Tree} {m : α → Margins} {n : α → ℕ}

/-- The probability of a table is at most one. -/
theorem probability_le_one (T : Table) : T.probability ≤ 1 :=
  ((mass_hypergeometric T.balanced T).trans (ite_eq_left rfl)).ge.trans (Law.pr_le_one _ _)

/-- The probability of a table can be computed to any number of places. -/
theorem approximable_probability {T : α → Table} (hT : PTime e T) : Approximable e fun a => (T a).probability := by
  have pos (a : α) : 0 < (T a).probability := by unfold Table.probability; positivity
  refine (Approximable.exp ?_ fun a => Real.log_nonpos (pos a).le (probability_le_one _)).congr
    fun a => (Real.exp_log (pos a)).symm
  simp (disch := positivity) only [Table.probability, Real.log_div, Real.log_mul, Table.margins, Margins.total]
  refine .sub (.add (.add ?_ ?_) (.add ?_ ?_)) (.add ?_ (.add (.add ?_ ?_) (.add ?_ ?_))) <;>
    exact .log_factorial (by polytime)

theorem ptime_table {z : α → ℕ} (hm : PTime e m) (hz : BTime e z) : PTime e fun a => (m a).table (z a) := by polytime

theorem pdec_fits {z : α → ℕ} (hm : PTime e m) (hz : BTime e z) : PDec e fun a => Fits (m a) (z a) := by
  refine .and (.leBinary ?_ ?_) (.and (.leBinary ?_ ?_) (.leBinary ?_ ?_)) <;> polytime

/-- The top left entry can be sampled to any precision. -/
theorem approx_corner (hn : PTime e n) (hm : PTime e m) (balanced : ∀ a, (m a).Balanced) (small : ∀ a, (m a).total ≤ 2 ^ n a) :
    PApprox e fun a => (corner (m a)).map Binary.mk := by
  have row (a : α) : (m a).r₀ ≤ 2 ^ n a := (Nat.le_add_right ..).trans (small a)
  refine approx_of_unimodal hn (by polytime) (fun a => unimodal_corner (balanced a)) (fun a => (mode_le _).trans (row a))
    (fun a z hz => ?_) ?_
  · rw [Law.mem_support, mass_corner (balanced a)] at hz
    exact (not_not.1 fun no => hz (ite_eq_right no)).1.trans (row a)
  · simp only [mass_corner (balanced _)]
    exact .ite (pdec_fits hm.weaken (.val .var)) (approximable_probability (ptime_table hm.weaken (.val .var)))

/-- The margins of the tables with at most `2 ^ n` dots. -/
abbrev SmallMargins (n : ℕ) : Type := {m : Margins // m.Balanced ∧ m.total ≤ 2 ^ n}

theorem pdec_smallMargins (hn : PTime e n) (hm : PTime e m) : PDec e fun a => (m a).Balanced ∧ (m a).total ≤ 2 ^ n a := by
  unfold Margins.Balanced Margins.total
  refine .and (.eqBinary ?_ ?_) (.leBinary ?_ ?_) <;> polytime

/-- They have short codes, so one number of coins serves them all. -/
theorem bounded_smallMargins (hn : PTime e n) : Bounded e fun a => SmallMargins (n a) := by
  have one := SmallIf.le_binary (BTime.powNat (.const 2) hn)
  obtain ⟨b, hb, le⟩ := one.prod (one.prod (one.prod one))
  refine ⟨b, hb, fun a ⟨m, balanced, small⟩ => le a (⟨m.r₀⟩, ⟨m.r₁⟩, ⟨m.s₀⟩, ⟨m.s₁⟩) ?_⟩
  simp only [Margins.Balanced, Margins.total] at balanced small ⊢
  omega

end Sampling

open Sampling in
/-- **Lemma 7.1.** One algorithm samples the hypergeometric distribution within `2 ^ -κ`, in time polynomial in `κ` and in
the number of digits of the margins. -/
theorem exists_sampler : Nonempty Sampler := by
  classical
  obtain ⟨ρ, hρ, close⟩ := (approx_corner (e := ext enc fun p : ℕ × ℕ => SmallMargins p.1) (n := fun p => p.1.1)
    (m := fun p => p.2.1) (by ptime) (by ptime) (fun p => p.2.2.1) fun p => p.2.2.2).exists_sample (k := fun p => p.1.2) (by ptime)
  obtain ⟨coins, draw, hcoins, hdraw, eq⟩ := PSample.common (Z := fun _ _ => Binary ℕ) (f := fun p m => ρ ⟨p, m⟩) hρ
    (bounded_smallMargins PTime.self.fst)
  refine ⟨{
    coins n κ := coins (n, κ)
    draw n κ m ω := if h : m.Balanced ∧ m.total ≤ 2 ^ n then (draw (n, κ) ⟨m, h⟩ ω).val else 0
    efficient_coins := hcoins.polyTime
    efficient_draw := efficient_iff.2 ?_
    close n κ m balanced small := ?_ }⟩
  · simp only [apply_dite Binary.mk]
    refine .dite (pdec_smallMargins (by ptime) (by ptime)) ?_ (.const _)
    exact hdraw.pull (fun p : {p : Σ p, Margins × Str (coins p) // p.2.1.Balanced ∧ p.2.1.total ≤ 2 ^ p.1.1} =>
      ⟨⟨p.1.1, p.1.2.1, p.2⟩, p.1.2.2⟩) ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd)
  · simpa only [eq, dite_eq_left (And.intro balanced small), law_map, Law.map_map, hypergeometric] using
      (close ⟨(n, κ), m, balanced, small⟩).map fun z => m.table z.val

end PermutablePRP
