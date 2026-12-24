import DepthHierarchy.Statements
import DepthHierarchy.Numbering
import DepthHierarchy.UpperBound
import DepthHierarchy.LowerBound
import DepthHierarchy.LowerBound.Sequent
import DepthHierarchy.LowerBound.Res
import DepthHierarchy.LowerBound.Frege
import DepthHierarchy.Simulation.Res
import DepthHierarchy.Simulation.Frege
/-!
# The propositional separations

All four are about the same 3-CNFs: the ordering principle, with its variables hidden in tables `d + 1` times over. Wide gates can
read the hidden values and repeat the short refutation (`upper_bound`). Narrow gates miss a share, so they collapse to decision
trees, against which the ordering principle can be defended (`separating_defensible`).
-/
namespace DepthHierarchy
open ProofSystems Complexity LK

/-- What we know about the 3-CNF `τ_{d,k,n}`. -/
structure Separates (τ : CNF ℕ) (c d k n : ℕ) : Prop where
  named : ∃ name, (separating d k n).Renamed name τ
  three : τ.WidthAtMost 3
  large : n ^ (d + 1) ≤ τ.size
  small : τ.size ≤ n ^ (c * (d + 1))
  easy : ∃ lines, LK.Refutation (DepthFanIn d (k + 1)) τ lines ∧ LK.size lines < τ.size ^ c
  hard : Defensible τ (d + 1) k (2 ^ n * 2) (4 * n)

theorem exists_separates : ∃ (c : ℕ) (τ : ℕ → ℕ → ℕ → CNF ℕ), 0 < c ∧
    PolyTimeIn (fun (d, k, n) => (τ d k n).size) (fun ((d, k, n) : ℕ × ℕ × ℕ) => τ d k n) ∧
    ∀ d k n, 2 ≤ n → 1 ≤ k → k ≤ n → Separates (τ d k n) c d k n := by
  obtain ⟨c₁, τ, time, numbered⟩ := exists_numbering
  obtain ⟨c₂, refutable⟩ := upper_bound
  refine ⟨c₁ + c₂ + 1, τ, Nat.succ_pos _, time, fun d k n hn hk hkn => ?_⟩
  obtain ⟨⟨name, renamed⟩, large, small⟩ := numbered d k n hn hk hkn
  obtain ⟨lines, R, short⟩ := refutable d k n hn hk hkn name _ renamed
  have le_size : n ≤ (τ d k n).size := (Nat.le_self_pow d.succ_ne_zero n).trans large
  refine ⟨⟨name, renamed⟩, fun C hC => ?_, large, small.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))),
    ⟨lines, R, ?_⟩, separating_defensible hn hk hkn renamed⟩
  · obtain ⟨c, rfl⟩ := (renamed.mem_iff C).1 hC
    exact le_rfl
  · calc LK.size lines ≤ (n ^ (d + 1)) ^ c₂ := by rwa [← pow_mul, Nat.mul_comm]
      _ ≤ (τ d k n).size ^ c₂ := Nat.pow_le_pow_left large _
      _ < _ := Nat.pow_lt_pow_right (by omega) (by omega)

theorem Separates.lower_bound {τ c d k n} (h : Separates τ c d k n) (hn : 2 ≤ n) {lines}
    (R : LK.Refutation (DepthFanIn d k) τ lines) : 2 ^ n ≤ LK.size lines :=
  (h.hard.lk_lines (by omega) h.three R).trans (length_le_size lines)

theorem fanIn_separation : FanInSeparation := by
  obtain ⟨c, τ, -, time, separates⟩ := exists_separates
  refine ⟨c, τ, time, fun d k n hn hk hkn => ?_⟩
  have h := separates d k n hn hk hkn
  exact ⟨h.three, h.large, h.small, h.easy.imp fun _ R => ⟨R.1, R.2.le⟩, fun _ => h.lower_bound hn⟩

/-- The integer part of the `e`th root of `N`. -/
theorem exists_root {e N : ℕ} (he : 0 < e) (hN : 2 ^ e ≤ N) : ∃ n : ℕ, 2 ≤ n ∧ n ^ e ≤ N ∧ (N : ℝ) ^ (1 / (2 * e : ℝ)) ≤ n := by
  have two : 2 ≤ Nat.nthRoot e N := (Nat.le_nthRoot_iff he.ne').2 hN
  refine ⟨_, two, Nat.pow_nthRoot_le (.inl he.ne'), ?_⟩
  have le : N ≤ Nat.nthRoot e N ^ (2 * e) := by
    rw [pow_mul]
    exact (Nat.lt_pow_nthRoot_add_one he.ne' N).le.trans (Nat.pow_le_pow_left (by nlinarith) e)
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity)]
  exact_mod_cast le

/-- A bottom level is at most one more level, so `LK_{d-1} ⊆ LK_{d-1,n}` and `LK_{d-1,n+1} ⊆ LK_d`. -/
theorem depth_separation : DepthSeparation := by
  obtain ⟨c, τ, hc, -, separates⟩ := exists_separates
  refine ⟨c, 1 / (2 * c), by positivity, fun d N hd hN => ?_⟩
  obtain ⟨n, hn, le, root⟩ := exists_root (Nat.mul_pos hc hd) hN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h := separates d n n hn (by omega) le_rfl
  have small := h.small.trans le
  obtain ⟨lines, R, short⟩ := h.easy
  refine ⟨_, h.three, small, ⟨lines, R.mono fun _ => DepthFanIn.depth, short.le.trans (Nat.pow_le_pow_left small c)⟩,
    fun lines R => ?_⟩
  have long := h.lower_bound hn (R.mono fun _ => Depth.depthFanIn)
  rw [div_div, mul_assoc, ← Nat.cast_mul]
  calc _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) root
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast long

theorem res_separation : ResSeparation := by
  obtain ⟨c, τ, -, -, separates⟩ := exists_separates
  obtain ⟨c', simulates⟩ := res_simulates
  refine ⟨c + c * c * c', fun k n hn hk hkn => ?_⟩
  have h := separates 0 k n hn hk hkn
  have small : (τ 0 k n).size ≤ n ^ c := by simpa using h.small
  obtain ⟨lines, R, short⟩ := h.easy
  obtain ⟨lines', R', short'⟩ := simulates (k + 1) _ lines k.succ_pos R
  refine ⟨_, h.three, small.trans (Nat.pow_le_pow_right (by omega) (by omega)), ⟨lines', R', ?_⟩,
    fun lines R => le_trans (by omega) (h.hard.res_lines (by omega) h.three R)⟩
  calc Res.size lines' ≤ ((n ^ c) ^ c) ^ c' := short'.trans (Nat.pow_le_pow_left (short.trans_le (Nat.pow_le_pow_left small c)) c')
    _ ≤ _ := by rw [← pow_mul n, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)

/-- **Theorem 16.1**, for the 3-CNFs `τ_{d-1,1,n}`. -/
theorem Separates.frege {c} {τ : ℕ → ℕ → ℕ → CNF ℕ} (separates : ∀ d k n, 2 ≤ n → 1 ≤ k → k ≤ n → Separates (τ d k n) c d k n)
    {F : Frege.System} (hF : F.Complete fregeBasis) : ∃ c : ℕ, ∀ d n : ℕ, 1 ≤ d → c ≤ n →
      (τ (d - 1) 1 n).WidthAtMost 3 ∧ (τ (d - 1) 1 n).size ≤ n ^ (c * d) ∧
      (∃ lines, FregeRefutation F (d + c) (τ (d - 1) 1 n) lines ∧ Frege.proofSize lines ≤ (τ (d - 1) 1 n).size ^ c) ∧
      (∀ lines, FregeRefutation F d (τ (d - 1) 1 n) lines → 2 ^ n ≤ Frege.proofSize lines) := by
  obtain ⟨c', simulates⟩ := frege_simulates hF
  obtain ⟨s, schemes⟩ : ∃ s, ∀ rule ∈ F, (Defender.schemes rule).length ≤ s :=
    ⟨_, fun _ h => List.le_sum_of_mem (List.mem_map_of_mem (f := fun rule => (Defender.schemes rule).length) h)⟩
  refine ⟨c + c' + c * c' + s + 2, fun d n hd hn => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h := separates d 1 n (by omega) le_rfl (by omega)
  have large := (Nat.le_self_pow d.succ_ne_zero n).trans h.large
  obtain ⟨lines, R, short⟩ := h.easy
  obtain ⟨lines', R', short'⟩ := simulates (d + 1) _ lines (R.mono fun _ => DepthFanIn.depth)
  refine ⟨h.three, h.small.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))),
    ⟨lines', ⟨R'.refutation, R'.basis, fun A hA => (R'.depth A hA).trans (by omega)⟩, ?_⟩, fun lines R => ?_⟩
  · calc Frege.proofSize lines' ≤ ((τ d 1 n).size ^ c) ^ c' := short'.trans (Nat.pow_le_pow_left short c')
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (le_trans (by omega) large) (by omega)
  · exact le_trans (by omega) (h.hard.frege_size (by omega) (fun rule mem => (schemes rule mem).trans_lt (by omega)) h.three R)

theorem frege_separation : FregeSeparation := by
  obtain ⟨c, τ, -, -, separates⟩ := exists_separates
  exact ⟨fun d n => τ (d - 1) 1 n, fun F hF => Separates.frege separates hF⟩

end DepthHierarchy
