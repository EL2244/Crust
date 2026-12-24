import Mathlib
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.ZeroKnowledge.EntropySums
import Shared.Cryptography.ZeroKnowledge.Guessing
import Shared.Cryptography.ZeroKnowledge.Hashing

/-! # Polarization

Entropy Difference is polarized by hashing. Draw an input `r` for the first circuit and an output `y` of the second, and reveal
the first circuit's output. If the circuits have `n` inputs, the entropy that is left in `(r, y)` is `n` minus the entropy gap.
So a hash of many such pairs, with `n` bits for each, is far from uniform or close to it, according to the sign of the gap.

Statistical Difference reduces to Entropy Difference, and the polarization lemma of Sahai and Vadhan follows. -/

noncomputable section
namespace Cryptography
open Complexity EntropyHashing

/-- A linear hash of `k` pairs of strings. -/
def hashPairs {t k n m : ℕ} (A : Matrix (Fin t) (Fin k × (Fin n ⊕ Fin m)) F2) (w : Fin k → Str n × Str m) : Str t :=
  A.mulVec fun j => Sum.elim (w j.1).1 (w j.1).2 j.2

theorem isUniversalHash_hashPairs (t k n m : ℕ) : (law (@hashPairs t k n m)).IsUniversalHash := by
  refine isUniversalHash_of_law_sub fun w w' ne => ?_
  simp only [hashPairs, ← Matrix.mulVec_sub]
  refine law_mulVec (F := F2) (sub_ne_zero.2 fun h => ne (funext fun i => ?_))
  exact Prod.ext (funext fun j => congrFun h (i, .inl j)) (funext fun j => congrFun h (i, .inr j))

namespace CircuitPair
variable (C : CircuitPair)

/-- A random input for the first circuit, and an independent output of the second. -/
def source : Law (Str C.inputs × Str C.outputs) := (unif (Str C.inputs)).prod (C.output 1)

theorem entropy_source : C.source.entropy - (C.source.map fun w => (C.circuit 0).run w.1).entropy = C.inputs - C.entropyGap := by
  have revealed : (C.source.map fun w => (C.circuit 0).run w.1) = C.output 0 :=
    congrArg (Law.map · (C.circuit 0).run) (Law.prod_map_fst (unif (Str C.inputs)) (C.output 1))
  have coins : (unif (Str C.inputs)).entropy = C.inputs := by simp [unif_fun, Law.entropy_iid, entropy_unif_F2]
  rw [revealed, source, Law.entropy_prod, coins, entropyGap]
  ring

theorem le_mass_source (w : Str C.inputs × Str C.outputs) (h : w ∈ C.source.support) :
    1 / 2 ^ (C.inputs + C.inputs + 2) ≤ C.source.mass w := by
  have coins (r : Str C.inputs) : (unif (Str C.inputs)).mass r = 1 / 2 ^ C.inputs := by simp [mass_unif]
  obtain ⟨r, hr⟩ := mem_support_law.1 (Law.mem_support_prod.1 h).2
  calc (1 : ℝ) / 2 ^ (C.inputs + C.inputs + 2)
      ≤ 1 / 2 ^ (C.inputs + C.inputs) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    _ = (unif (Str C.inputs)).mass w.1 * (unif (Str C.inputs)).mass r := by rw [coins, coins, pow_add, div_mul_div_comm, one_mul]
    _ ≤ C.source.mass w := by
      rw [source, Law.mass_prod]
      exact mul_le_mul_of_nonneg_left (Law.mass_le_pr _ (E := ((C.circuit 1).run · = w.2)) hr) (Law.mass_nonneg _ _)

/-- How far a hash of `k` samples of the source is from uniform, given the key and the first circuit's outputs. -/
def hashBias (k : ℕ) : ℝ :=
  bias (unif _) (@hashPairs (k * C.inputs) k C.inputs C.outputs) (C.source.iid (Fin k)) fun w i => (C.circuit 0).run (w i).1

/-- The number of samples that brings the error down to `2⁻ᵘ`. -/
def copies (u : ℕ) : ℕ := 2 * slack (C.inputs + C.inputs + 2) u

theorem hashBias_polarized {k u : ℕ} (hk : k = C.copies u) :
    (1 ≤ C.entropyGap → 1 - 1 / 2 ^ u ≤ C.hashBias k) ∧ (C.entropyGap ≤ -1 → C.hashBias k ≤ 1 / 2 ^ u) := by
  have count : Fintype.card (Fin k) = 2 * slack (C.inputs + C.inputs + 2) u := (Fintype.card_fin k).trans hk
  have range : Fintype.card (Str (k * C.inputs)) = 2 ^ (Fintype.card (Fin k) * C.inputs) := by simp
  have far := far_of_entropy_le (μ := C.source) (fun w => (C.circuit 0).run w.1) (unif _)
    (@hashPairs (k * C.inputs) k C.inputs C.outputs) (Nat.le_add_left ..) C.le_mass_source count range
  have close := close_of_le_entropy (μ := C.source) (fun w => (C.circuit 0).run w.1) (unif _)
    (@hashPairs (k * C.inputs) k C.inputs C.outputs) (Nat.le_add_left ..) C.le_mass_source count range
  rw [entropy_source] at far close
  rw [unif_map] at close
  unfold hashBias
  exact ⟨fun yes => far (by linarith), fun no => close (isUniversalHash_hashPairs _ _ _ _) (by linarith)⟩

/-- The hashing experiment can be written as a pair of circuits. -/
theorem exists_distance_eq_hashBias {α : Type} {e : α → Tree} {C : α → CircuitPair} {k : α → ℕ} (hC : PTime e C)
    (hk : PTime e k) : ∃ f : α → CircuitPair, PTime e f ∧ ∀ a, (f a).distance = (C a).hashBias (k a) := by
  have hn := ptime_inputs hC
  have hm := ptime_outputs hC
  have key : PSample e fun a =>
      unif (Matrix (Fin (k a * (C a).inputs)) (Fin (k a) × (Fin (C a).inputs ⊕ Fin (C a).outputs)) F2) :=
    .unif (.matrix (by ptime) (by ptime))
  have samples : PSample e fun a => (C a).source.iid (Fin (k a)) :=
    ((PSample.unif (.cube hn)).prod (psample_output hC (.const 1))).iid (.fin hk)
  unfold hashBias bias hashPairs
  exact (PSample.exists_circuitPair (e := e) (by ptime) (by ptime)).imp fun _ h => ⟨h.1, h.2.1⟩

end CircuitPair

/-- **Entropy Difference can be polarized.** -/
theorem entropyDifference_polarizable : entropyDifference.Polarizable := by
  obtain ⟨f, hf, eq⟩ := CircuitPair.exists_distance_eq_hashBias (e := enc) (C := fun p : CircuitPair × ℕ => p.1)
    (k := fun p => p.1.copies p.2) (by ptime) (by unfold CircuitPair.copies slack; ptime)
  exact ⟨f, hf.polyTime, fun C yes u => ((C.hashBias_polarized rfl).1 yes).trans (eq (C, u)).ge,
    fun C no u => (eq (C, u)).le.trans ((C.hashBias_polarized rfl).2 no)⟩

/-- Statistical Difference is decided by the entropy of the bit that chooses between the circuits, given a sample. -/
theorem statisticalDifference_reducesTo_entropyDifference :
    (statisticalDifference (2 / 3) (1 / 3)).ReducesTo entropyDifference := by
  have sample : PSample enc fun C : CircuitPair => labelledSample C.output := by unfold labelledSample; ptime
  have sum : PEntropy enc fun C : CircuitPair => equivocation C.output :=
    .condEntropy (f := fun _ => Prod.fst) (g := fun _ => Prod.snd) sample PTime.var.fst PTime.var.snd
  refine sum.neg.reducesTo (neg_lt_neg binaryEntropy_sixth_lt) (fun C (far : 2 / 3 ≤ statDist _ _) => ?_)
    fun C (near : statDist _ _ ≤ 1 / 3) => by linarith [le_equivocation C.output]
  exact neg_le_neg ((equivocation_le C.output).trans (binaryEntropy_le_binaryEntropy
    (by linarith [statDist_le_one (C.output 0) (C.output 1)]) (by linarith) (by norm_num)))

end Cryptography

namespace Complexity.PromiseProblem
open Cryptography
variable {α β : Type} [Coded α] [Coded β] {A : PromiseProblem α} {B : PromiseProblem β}

theorem ReducesTo.polarizable (h : A.ReducesTo B) (hB : B.Polarizable) : A.Polarizable :=
  let ⟨f, hf, yes, no⟩ := h
  let ⟨g, hg, far, near⟩ := hB
  have first : PTime enc fun p : α × ℕ => f p.1 := hf.ptime.pull Prod.fst (PTime.self (α := α × ℕ)).fst
  ⟨fun p => g (f p.1, p.2), (hg.ptime.pull _ (first.pair (PTime.self (α := α × ℕ)).snd)).polyTime,
    fun x hx => far _ (yes x hx), fun x hx => near _ (no x hx)⟩

/-- A problem that can be polarized reduces to Statistical Difference with any thresholds strictly between 0 and 1. -/
theorem Polarizable.reducesTo (h : A.Polarizable) {far near : ℝ} (pos : 0 < near) (gap : near < far) (lt : far < 1) :
    A.ReducesTo (statisticalDifference far near gap) := by
  obtain ⟨f, hf, yes, no⟩ := h
  obtain ⟨u, small⟩ := exists_pow_lt_of_lt_one (lt_min pos (sub_pos.2 lt)) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [div_pow, one_pow, lt_min_iff] at small
  exact ⟨fun x => f (x, u), (hf.ptime.pull _ ((PTime.self (α := α)).pair (.const u))).polyTime,
    fun x hx => show far ≤ _ by linarith [yes x hx u, small.2], fun x hx => (no x hx u).trans small.1.le⟩

end Complexity.PromiseProblem

/-- **The polarization lemma.** -/
theorem Cryptography.statisticalDifference_polarizable : (statisticalDifference (2 / 3) (1 / 3)).Polarizable :=
  statisticalDifference_reducesTo_entropyDifference.polarizable entropyDifference_polarizable

theorem Cryptography.entropyDifference_reducesTo_statisticalDifference :
    entropyDifference.ReducesTo (statisticalDifference (2 / 3) (1 / 3)) :=
  entropyDifference_polarizable.reducesTo (by norm_num) _ (by norm_num)
