import RecursiveVerifier.Fold
import RecursiveVerifier.WideFrontField
/-! Folds over sub-cubes: what a claim on the node's cube says when the child has fewer row, block or id bits, or is wide. -/
open Finset
namespace RecursiveVerifier
open TowerProofs TowerField
variable {g b s : ℕ} {Mt : ℕ → ℕ → ℕ → FF}
theorem ipG (A B C D : ℕ → FF) : ip (g + b + 8 + s) (t4 g b fun x y z q => A x * B y * C z * D q) (Mx g b Mt) =
    ∑ q ∈ range (2 ^ s), D q * ∑ z ∈ range (2 ^ 8), C z * ∑ y ∈ range (2 ^ b), B y * ∑ x ∈ range (2 ^ g), A x * Mt q x (z + 256 * y) :=
  (t4_sum g b s fun x y z q => A x * B y * C z * D q * Mt q x (z + 256 * y)).trans (by simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
/-- an accumulator over a smaller cube -/
theorem sub_ip {p q r u : List FF} (l : p.length ≤ g ∧ q.length ≤ b ∧ r.length = 8 ∧ u.length ≤ s) :
    ip (g + b + 8 + s) (t4 g b fun x y z i => eqT p x * eqT q y * eqT r z * eqT u i) (Mx g b Mt) = mle (p ++ (q ++ (r ++ u))) (Mx p.length q.length Mt) := by
  simp only [ipG, sum_eqT l.1, sum_eqT l.2.1, sum_eqT l.2.2.1.le, sum_eqT l.2.2.2, OracleLayers.mle_app]
  exact mle_cg fun _ _ => mle_cg fun _ c => mle_cg fun _ d => mle_cg fun _ e => by rw [l.2.2.1] at c ⊢; simp only [Mx, t4, dm c, dm d, dm e]
/-- the block rows of a wide child: slots 3..5, gate r in row 256 (r mod 64) + r / 64 -/
theorem w1W_ip {N : Fr FF HiddenFolds.Cl} {lt} (l : 14 ≤ g ∧ 6 ≤ b ∧ 3 ≤ s) (h : ∀ q < 3, ∀ r < 16384, Mt (q + 3) (r % 64 * 256 + r / 64) = N.Mb q r) (a) {x w : List FF} (lx : x.length = lt + 15) (lw : w.length = 8) (v : ℕ → FF) : let y := (x.drop (lt + 1)).reverse
    ip (g + b + 8 + s) (t4 g b fun i j z q => eqT (y.drop 6 ++ y.take 6) i * trunc 64 v j * eqT w z * [0, 0, 0, a, a ^ 2, 1].getD q 0) (Mx g b Mt) = ∑ c ∈ range 64, mle w (fun j => (wf N lt).M a x (j + 256 * c)) * v c := by
  intro y; have n : y.length = 14 := by simp [y, lx]
  have e : ∀ q < 3, ∀ c, mle (y.drop 6 ++ y.take 6) (Mt (q + 3) · c) = mle (x.drop (lt + 1)) fun R => N.Mb q (IndexMaps.brev 14 R) c := fun q m c => by
    rw [mle_rev (by simp [lx]) (N.Mb q · c), OracleLayers.mle_app, mle_sw]; conv_rhs => rw [show (x.drop (lt + 1)).reverse = y.take 6 ++ y.drop 6 from (List.take_append_drop 6 y).symm, OracleLayers.mle_app]
    refine mle_cg fun i c => mle_cg fun j d => ?_
    simp only [List.length_drop, List.length_take, n, show min 6 14 = 6 from rfl] at c d ⊢; rw [← h q m _ (by omega)]; congr 1; omega
  rw [ipG, ← sum_subset (range_mono ((show 6 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_right two_pos l.2.2))) fun q _ m => by rw [List.getD_eq_default _ _ (by simpa using m), zero_mul]]
  simp only [sum_eqT lw.le, Fr.stc (show 64 ≤ 2 ^ b from Nat.pow_le_pow_right two_pos l.2.1), sum_eqT (show (y.drop 6 ++ y.take 6).length ≤ g by simp [n]; omega), Wf.M, mle_s]
  generalize range 64 = I; simp [sum_range_succ, ← e, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
/-- the glue rows of circuit id, any coefficients -/
theorem w2G_ip {id} (l : 5 ≤ s ∧ id < 2 ^ (s - 5)) (cf : ℕ → FF) {t Q : List FF} (lt : t.length ≤ g) (lq : 8 ≤ Q.length ∧ Q.length ≤ b + 8) :
    ip (g + b + 8 + s) (t4 g b fun x y z q => eqT t x * eqT (Q.drop 8) y * eqT (Q.take 8) z * if q / 32 = id then cf (q % 32) else 0) (Mx g b Mt) = mle Q fun y => ∑ q ∈ range 32, cf q * mle t (Mt (q + 32 * id) · y) := by
  rw [ipG, ← Nat.add_sub_cancel' l.1, pow_add, sum_split, sum_eq_single id (fun j _ n => sum_eq_zero fun q m => by rw [show 2 ^ 5 = 32 from rfl] at m ⊢; simp [(dm (mem_range.1 m) j).2, n]) (by simp [l.2]), mle_s]
  refine sum_congr rfl fun q m => ?_
  have := mle2 Q lq.1 fun z y => mle t (Mt (q + 32 * id) · (z + 2 ^ 8 * y)); simp only [Nat.mod_add_div] at this
  rw [show 2 ^ 5 = 32 from rfl, (dm (mem_range.1 m) id).1, (dm (mem_range.1 m) id).2, if_pos rfl, this, ← mle_sw]
  simp only [sum_eqT (List.length_take_le 8 Q), sum_eqT (show (Q.drop 8).length ≤ b by simp; omega), sum_eqT lt]; rfl
end RecursiveVerifier
