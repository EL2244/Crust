import Vrf.Lattice.Proof.Rate.Assemble
import Vrf.Lattice.Proof.Rate.Charges
import Vrf.Lattice.Proof.Rate.Pairs
import Vrf.Lattice.Proof.Rate.Guards
import Vrf.Lattice.Proof.Rate.Plain
import Vrf.Lattice.Proof.Rate.Cuts
import Vrf.Lattice.Proof.Bytes.Small
/-! # The rate at the four sets, from Lemma 8 -/
namespace Vrf.Lattice.Rate
theorem mono {P : Params} {r r' : ℝ} (h : Succeeds P r) (e : r' ≤ r) : Succeeds P r' := fun S =>
  (ENNReal.toReal_mono (Common.event_ne_top _ _) (PMF.toOuterMeasure_mono _ fun u hu => by
    obtain ⟨⟨c, a, b⟩, -⟩ := hu; exact ⟨c, a, b.trans_le e⟩)).trans (h S)
theorem shape {P : Params} {b : ℝ} (hb : b ≤ zMeets P) (half : 1 / 2 ≤ b) (s : P.Sized) (h : P.logμ ≤ 8 ∧ 2 ≤ P.T ∧
    P.L1.logB + 2 ≤ P.L1.logq ∧ P.L2.logB + 2 ≤ P.L2.logq ∧ 2 ≤ P.L1.logB * P.L1.ℓ ∧ 2 ≤ P.L2.logB * P.L2.ℓ) : Shape P :=
  ⟨s, h.1, h.2.1, half.trans hb, h.2.2⟩
theorem sized : AllSized := allSized
macro "sums" : tactic => `(tactic| (refine ⟨?_, by decide +kernel, by decide +kernel, by norm_num, ?_⟩ <;>
  norm_num [per, base, Params.p, Params.Δ, Params.G, cat1, cat3, cat5, tight]))
theorem rate1 (h : Smooth cat1 400) : Succeeds cat1 0.174 :=
  succeeds_of charges pairs guards (a := 29) (shape meets_z1 (by norm_num) sized.1 (by decide)) h Walk.survival_sets.1.1 plainSets.1
    cutSets.1.1 cutSets.1.2 (by norm_num) (by norm_num) (by sums)
theorem rate3 (h : Smooth cat3 637) : Succeeds cat3 0.282 :=
  succeeds_of charges pairs guards (a := 42) (shape meets_z3 (by norm_num) sized.2.1 (by decide)) h Walk.survival_sets.2.1.1 plainSets.2.1
    cutSets.2.1.1 cutSets.2.1.2 (by norm_num) (by norm_num) (by sums)
theorem rate5 (h : Smooth cat5 856) : Succeeds cat5 0.175 :=
  succeeds_of charges pairs guards (a := 37) (shape meets_z5 (by norm_num) sized.2.2.1 (by decide)) h Walk.survival_sets.2.2.1.1
    plainSets.2.2 cutSets.2.2.1 cutSets.2.2.2 (by norm_num) (by norm_num) (by sums)
theorem rateTight (h : Smooth tight 398) : Succeeds tight 0.152 :=
  succeeds_of charges pairs guards (a := 29) (shape plain_tight.z (by norm_num) sized.2.2.2 (by decide)) h Walk.survival_sets.2.2.2.1
    plain_tight ⟨cutSets.1.1.m, cutSets.1.1.v, cutSets.1.1.f⟩ ⟨cutSets.1.2.m, cutSets.1.2.v, cutSets.1.2.f⟩ (by norm_num) (by norm_num)
    (by sums)
end Vrf.Lattice.Rate
