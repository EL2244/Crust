import EkexMemory.Decoding.Computed
import EkexMemory.Decoding.UnionBound

/-! # Alice decodes correctly except with probability 0.00226 -/

noncomputable section
namespace EkexMemory
open EKEX Threshold

theorem trueDistance_eq : ((signedSum 53 2010 32).map fun x => lee (x / 2)).sumIid 63360 = trueDistance := by
  have half (k : ZMod 53) : (2 * k - ((2010 : ℕ) + 2 * (32 : ℕ))) / 2 = k + 23 := by
    rw [div_eq_iff two_ne_zero]
    revert k
    decide +kernel
  rw [trueDistance, signedSum, Law.map_map]
  simp only [half]

/-- The event 𝒦ⱼ fails with probability at most δ / 2, for every sign vector `w`. A sample is a pair (μ, e). -/
theorem pr_not_decodable {n : ℕ} (room : 2042 ≤ n) (w : Fin n → Bool) :
    ((((unif (Fin 4 → ZMod 53)).prod (noise 53 n 2010 32)).iid (Fin 63360)).pr fun sample =>
      ¬Decodable fun i => ((sample i).1, (sample i).2 ⬝ᵥ fun k => sign (w k))) ≤ 0.00226 := by
  have bound := pr_not_decodable_le (d := 4) (ν := 63360) (signedSum 53 2010 32)
  rw [trueDistance_eq, ← wrongDistance, Nat.cast_ofNat, ← noise_map_dotProduct room w, ← (unif _).map_id,
    Law.map_prod_map, Law.iid, Law.pi_map, Law.pr_map] at bound
  exact bound.trans ex_unionBound_le

end EkexMemory
