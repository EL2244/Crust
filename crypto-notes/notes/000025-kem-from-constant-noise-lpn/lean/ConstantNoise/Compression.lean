import ConstantNoise.Compression.Certificate
import ConstantNoise.Compression.Visit
import Shared.Probability.Coupling

/-!
# The compression preserves the noise

Part (a) of the theorem has three steps.

1. The digits that Compress takes from its registers are within 2^-136.3 of exactly uniform ones (`Registers`, `Coins`, `Visit`).
2. With exact digits, no output is more likely than it is under Sim(Z + E) (`Biases`, `Solving`, `Exact`). So the statistical
   distance is the probability of an abort.
3. This probability is below 2^-131.5 (`Risk`, `Rank`, and a computation: `Transitions`, `Recursion`, `Numbers`, `Certificate`).

Part (b) is in `Sim`, and part (c) follows from the other two.
-/

noncomputable section
namespace ConstantNoise.Compression

/-- Compress with exactly uniform digits. -/
def exactCompress (ω : PublicString) (Z : Body) : Law (Option Compressed) :=
  exactVisit (pieceStream 21 ω.1) tree ((pieceStream 21 ω.2).take _) (reread Z) fun _ => 56

def exactlyCompressed (Z : Body) : Law (PublicString × Option Compressed) :=
  (unif PublicString).bind fun ω => (exactCompress ω Z).map (ω, ·)

/-- Sim(Z + E) -/
def simulated (Z : Body) : Law (PublicString × Option Compressed) :=
  (noiseMatrix.bind fun E => sim (Z + E)).map fun p => (p.1, some p.2)

theorem scaled_root {l : ℕ} : Scaled fun _ : Fin l => 56 := fun _ => by norm_num

/-! ## 1. The digits are nearly exact -/

theorem tree_coins : coinsRead tree + fillings (drawsMade tree) ≤ 12463056 * 1088 ∧ drawsMade tree = 11800890 := by
  rw [tree_eq]
  decide +kernel

theorem close_exactCompress (ω : PublicString) (Z : Body) :
    Close (digitLoss (drawsMade tree)) (law fun coins => compress ω coins Z) (exactCompress ω Z) := by
  have close := (visits_exactVisit (pieceStream 21 ω.1) tree (pieceStream 21 ω.2) (reread Z) scaled_root).yields.start
    tree_coins.1
  rwa [← law_pieceStream (count := 12463056) (.inl ⟨rfl, rfl⟩) rfl, law_map] at close

theorem close_exactlyCompressed (Z : Body) : Close (50000 / 2 ^ 152) (compressed Z) (exactlyCompressed Z) :=
  (Close.bind (unif PublicString) fun ω => (close_exactCompress ω Z).map (ω, ·)).mono <| by
    rw [tree_coins.2, digitLoss]
    norm_num

/-! ## 2. No output is too likely -/

/-- The density of the noise that an output stands for. -/
def noiseDensity (Z : Body) (ω : PublicString) (y : Compressed) : ℝ := Nat.card Body * noiseMatrix.mass (Z + expand ω y)

theorem exactCompress_density (ω : PublicString) (Z : Body) : DensityAtMost (exactCompress ω Z) (noiseDensity Z ω) := by
  refine (exactVisit_density _ tree _ _ scaled_root).congr fun y => ?_
  rw [← expand_eq_nodeWord, ← mass_noise bitLength_body.symm, reread_add, reread_reread (by rw [bitLength_body]; simp),
    noiseDensity, noiseMatrix, expand]

/-- Sim(Z + E) has exactly this density. -/
theorem ex_sim_noisy (Z : Body) (φ : PublicString × Compressed → ℝ) :
    (noiseMatrix.bind fun E => sim (Z + E)).ex φ = (unif _).ex fun ω => (unif _).ex fun y => noiseDensity Z ω y * φ (ω, y) := by
  have shifted (Y : Body) : (noiseMatrix.map (Z + ·)).mass Y = noiseMatrix.mass (Z + Y) := by
    rw [← noiseMatrix.mass_map_of_injective (add_right_injective Z), Complexity.LinearBits.add_add_cancel_left]
  refine (ex_bind_fibre (f := fun p : PublicString × Compressed => expand p.1 p.2) expand_add_correction
    (noiseMatrix.map (Z + ·)) φ).trans ?_
  simp only [shifted, noiseDensity]
  exact ex_unif_pair _

theorem close_simulated (Z : Body) :
    Close ((unif PublicString).ex fun ω => (exactCompress ω Z).mass none) (exactlyCompressed Z) (simulated Z) := by
  refine close_of_pr_le fun E => ?_
  rw [simulated, Law.pr_map, Law.pr.eq_1 (noiseMatrix.bind _), ex_sim_noisy, ← Law.ex_add, exactlyCompressed, Law.pr_bind]
  exact Law.ex_mono _ fun ω => (exactCompress_density ω Z).pr_le fun result => E (ω, result)

/-! ## 3. Aborts are rare -/

theorem aborts_le_meanRisk (Z : Body) :
    ((unif PublicString).ex fun ω => (exactCompress ω Z).mass none) ≤ meanRisk tree (.pure 56) := by
  let aborts (β o : Tape) := (exactVisit β tree (o.take _) (reread Z) fun _ => 56).mass none
  calc _ = (law (pieceStream 21 : (Fin 1040 → Str 1344) → Tape)).ex fun β =>
        (law (pieceStream 21 : (Fin 25816 → Str 1344) → Tape)).ex (aborts β) := by
        simp only [ex_law, aborts, exactCompress]
        exact ex_unif_pair _
    _ = (unif (Str (1040 * 1344))).ex fun β => abortChance (tape β) tree (reread Z) fun _ => 56 := by
        rw [law_pieceStream (count := 1040) (.inr ⟨rfl, rfl⟩) rfl, law_pieceStream (count := 25816) (.inr ⟨rfl, rfl⟩) rfl]
        simp only [ex_law, aborts, abortChance, ← ex_unif_take tree_lengths.2]
    _ ≤ _ := by
        refine Law.ex_mono _ fun β => ?_
        have le := abortChance_le (tape β) tree (reread Z) inRange_root
        rwa [Law.iid, Law.pi_pure, Law.ex_pure] at le

theorem total_distance : (50000 / 2 ^ 152 + 1480000 / 2 ^ 152 : ℝ) < 2 ^ (-131.4 : ℝ) := by
  refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
  rw [← Real.rpow_natCast (2 ^ (_ : ℝ)), ← Real.rpow_mul two_pos.le, show (-131.4 * (5 : ℕ) : ℝ) = -(657 : ℕ) by norm_num,
    Real.rpow_neg two_pos.le, Real.rpow_natCast]
  norm_num

end Compression

open Compression

/-- **Compression**, part (a). -/
theorem compression_adds_noise : CompressionAddsNoise := by
  intro Z
  have close := (close_exactlyCompressed Z).trans ((close_simulated Z).mono ((aborts_le_meanRisk Z).trans meanRisk_tree))
  exact close.statDist_le.trans_lt total_distance

/-- **Compression**, part (c). Couple the two laws of part (a), and read E off the output of Sim. -/
theorem compression_coupling : CompressionCoupling := by
  intro Z
  obtain ⟨π, ⟨first, second⟩, differ⟩ := exists_optimal_coupling (compressed Z) (simulated Z)
  let noise (p : PublicString × Option Compressed) : Body := expand p.1 (p.2.getD 0) - Z
  have noisy : (simulated Z).map noise = noiseMatrix := by
    refine noiseMatrix.bind_congr (f := fun E => (sim (Z + E)).map fun p => expand p.1 p.2 - Z) (g := Law.pure) fun E => ?_
    rw [← Law.map_const (sim (Z + E)) E]
    exact Law.map_congr_support _ fun p mem => sub_eq_iff_eq_add'.2 (sim_is_exact.1 _ p mem)
  refine ⟨π.map fun p => (p.1, noise p.2), ⟨first, (congrArg (Law.map · noise) second).trans noisy⟩, ?_⟩
  refine lt_of_le_of_lt ?_ (differ.trans_lt (compression_adds_noise Z))
  rw [Law.pr_map]
  refine π.pr_mono_support fun p mem bad same => bad ?_
  obtain ⟨q, -, output⟩ := Law.mem_support_map.1 (show p.2 ∈ (simulated Z).support from
    second ▸ Law.mem_support_map.2 ⟨p, mem, rfl⟩)
  simp only [same, ← output]
  exact ⟨q.2, rfl, (add_sub_cancel ..).symm⟩

end ConstantNoise
