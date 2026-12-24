import ThreeXors.IndependentFactors.Shifts.Hybrids.ShownTablesLookUniform
import ThreeXors.IndependentFactors.Shifts.Identity.IdentityForFirstComponent
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.IdentityAtCommonZeros
import ThreeXors.IndependentFactors.Shifts.Reduction.AggregatesAreAffine
import ThreeXors.IndependentFactors.Shifts.Reduction.ViewOfDistinguisher

/-! # The distribution of the output (Lemma 27.7(c))

If the open data are active for the hidden bits, the identities say that the output of the reduction is the view of the
revealed tables at another free part, with the shift multiplied by β plus the hidden bit. The change of the free part is
a permutation, so the distributions agree (`law_outputAt`). For fixed coins, a small circuit computes the output from
the open data (`hasCirc_outputAt`). -/

noncomputable section

set_option synthInstance.maxSize 512

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical

/-- The spaces of the revealed tables are those of a display. -/
theorem Whole.space_eq_listed (S : Whole) : S.space = listedSpace S.A.chart S.B.chart S.seedSpace none := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ <;> first | rfl | (simp only [Whole.space, listedSpace]; congr)

namespace Maps
variable {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε) (ω : μ.Coins) (m₀ : S.Tb) (β : F2)

/-- The output of the reduction, as a function of the free part and the open data. -/
noncomputable def outputAt (f : Free S.A.chart S.B.chart) (y : S.Open) : View S.Seed S.A.chart S.B.chart :=
  μ.output ω y m₀ (fun g => f.1 g) (fun l => f.2 l) β

/-- Lemma 27.14: for fixed coins the output has a small circuit, because it depends on the open data only through the
aggregates, which are affine. -/
theorem hasCirc_outputAt (few : S.Few (2 ^ S.n)) (bits : Fintype.card S.Pb + 3 ≤ 2 ^ S.n) (f) :
    HasCirc (μ.outputAt ω m₀ β f) ((2 ^ S.n) ^ 6) := by
  -- Compute the aggregates by an affine map, and restrict a fixed vector to their common zeros.
  have seed := (hasCirc_onZeros le_rfl few.shown).comp ((μ.isAddAffine_seed ω).hasCirc.prodMk
    ((IsProj.const (μ.frames ω m₀, fun o : Option S.B.chart.Lane =>
      o.elim (μ.known ω m₀ (fun g => f.1 g) + β • (m₀ * μ.shift ω none)) fun l =>
        f.2 l + μ.lane.known (μ.laneKey ω) (fun g => f.1 g) l + β • μ.shift ω (some l))).hasCirc (s := 0)))
  refine seed.mono ?_
  -- The affine map has at most Z + Z^2 input bits and Z^2 output bits.
  have seeds : Fintype.card S.Seed ≤ 2 ^ S.n := le_trans (by simp) few.shown
  have tri := Nat.mul_le_mul_right (2 ^ S.n) few.tri
  have table : len S.Tb = 2 ^ S.n := by simp
  simp only [len_prod, len_fun (ι := S.Seed), len_fun (ι := S.Tri), len_fun (ι := S.Pb), len_fun (ι := Fin _),
    Fintype.card_fin, table, len_F2]
  generalize 2 ^ S.n = Z at *
  calc _ ≤ 2 * Z ^ 2 + Z * Z * (Z + Z * Z) := by
        refine Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_right _ seeds) ?_) _
        nlinarith [Nat.zero_le (Fintype.card S.Tri * Fintype.card S.Pb * Z)]
    _ = 2 * Z ^ 2 + Z ^ 3 + Z ^ 4 := by ring
    _ ≤ 1 * Z ^ 5 + Z ^ 5 + Z ^ 5 := by
        have : Z * Z ^ 2 ≤ 1 * Z ^ 5 := by rw [one_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.add_le_add (Nat.add_le_add ((Nat.mul_le_mul_right _ (by omega)).trans this)
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right (by omega) (by omega))
    _ = 3 * Z ^ 5 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (by omega)).trans_eq (pow_succ' ..).symm

variable {y : S.Open} {c : S.Vec} (h : S.Active c y)
include h

/-- Theorem 25.17 for this reduction: at the common zeros, the known part of a noise factor is that factor plus the
hidden bit times its shift, for some table t' in its space. -/
private theorem exists_factor_remainder (ϱ : Frame → S.A.chart.S) (l) :
    ∃ t ∈ S.B.chart.B l, BiasedNoise.zeros (μ.seed ω y) * μ.lane.known (μ.laneKey ω) (fun g => ϱ g) l =
      BiasedNoise.zeros (μ.seed ω y) * (t +
        ∑ e, (ϱ (S.B.chart.helper l e) + μ.frameIncrement ω y c (S.B.chart.helper l e) +
          μ.lane.H (μ.laneKey ω) c (S.B.chart.helper l e)) * μ.lane.q (μ.laneKey ω) c (μ.vals ω y c) l e +
        (ϱ (S.B.chart.frame l) + μ.frameIncrement ω y c (S.B.chart.frame l) +
          μ.lane.H (μ.laneKey ω) c (S.B.chart.frame l)) * μ.lane.w (μ.laneKey ω) l +
        c S.v₀ • μ.lane.z (μ.laneKey ω) l) := by
  have outputs : S.A.chart.S = Lane.Data.outputs S.B :=
    Lane.S_eq_outputs (by rw [S.good.graded.other, Bool.not_not])
  have gain (g) : ∑ φ with S.lanes.rootFrame φ = g, S.D.sinkValue (μ.sinkTable ω y) (fun g => μ.wval ω y c g.1) φ =
      μ.frameIncrement ω y c g := by
    unfold frameIncrement
    congr
    exact Subsingleton.elim _ _
  obtain ⟨t, ht, e⟩ := μ.lane.identity (S.D.good S.numbered S.τ_good S.ν_good) (μ.laneKey ω) (μ.lane_runs ω h)
    (ϱ₀ := fun g => ϱ g) (f := fun g => ϱ g + μ.frameIncrement ω y c g + μ.lane.H (μ.laneKey ω) c g)
    (fun g => outputs.le (add_mem (ϱ g).2 (gain g ▸ μ.frameIncrement_mem ω h g))) (fun g => gain g ▸ rfl) l
  refine ⟨t, ht, ?_⟩
  rw [BiasedNoise.zeros, Fintype.prod_sum_type, mul_assoc, mul_assoc]
  exact congrArg _ e

/-- The output is the view of the revealed tables, once the increments and some tables `b` are added to the free
part. -/
private theorem exists_outputAt_eq (ϱ : Frame → S.A.chart.S) : ∃ b : ∀ l, S.B.chart.B l, ∀ t,
    μ.outputAt ω m₀ β (ϱ, t) y = viewOf none m₀ (β + c S.v₀)
      (ϱ + fun g => ⟨_, μ.frameIncrement_mem ω h g⟩, t + b) (μ.shown ω y c) := by
  choose b mem hb using μ.exists_factor_remainder ω h ϱ
  refine ⟨fun l => ⟨b l, mem l⟩, fun t => Prod.ext rfl (Prod.ext rfl (funext fun o => ?_))⟩
  cases o with
  | none =>
    refine (mul_add ..).trans ((congrArg (· + _) (μ.first_component_identity ω h m₀ _)).trans ?_)
    rw [← mul_add, add_assoc, ← add_smul, add_comm (c S.v₀)]
    rfl
  | some l =>
    change BiasedNoise.zeros (μ.seed ω y) * (t l + μ.lane.known _ (fun g => ϱ g) l + β • μ.lane.z (μ.laneKey ω) l) = _
    rw [mul_add, mul_add, hb, ← mul_add, ← mul_add, ← add_assoc, ← add_assoc, ← add_assoc, add_assoc _ _ (β • _),
      ← add_smul, add_comm (c S.v₀)]
    rfl

/-- Lemma 27.7(c): for a uniform free part, the output is distributed as the view of the revealed tables for the bit `β`
plus the hidden bit. -/
theorem law_outputAt : (law fun f => μ.outputAt ω m₀ β f y) =
    law fun f => viewOf none m₀ (β + c S.v₀) f (μ.shown ω y c) := by
  choose b hb using μ.exists_outputAt_eq ω m₀ β h
  -- Adding the increments to ϱ, and then `b ϱ` to t', leaves the free part uniform.
  exact (law_congr fun f : Free _ _ => hb f.1 f.2).trans (law_comp
    (law_pair_unif (law_add_right _) fun ϱ => law_add_right (b ϱ))
    fun f => viewOf none m₀ (β + c S.v₀) f (μ.shown ω y c))

end Maps

end Pke.IndependentFactors.Shift
