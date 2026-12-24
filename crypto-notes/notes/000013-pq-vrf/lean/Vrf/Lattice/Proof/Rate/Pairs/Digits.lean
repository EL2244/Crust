import Vrf.Lattice.Proof.Rate.Pairs.Count
import Vrf.Lattice.Proof.Rate.Plan
import Vrf.Math.UnifHom
/-! # The calls of Cut at one place: under a uniform multiple of 4, their blocks are uniform and independent -/
noncomputable section
namespace Vrf.Lattice.Rate.Pairs
open Classical Common Finset Function
open scoped ENNReal
variable (M : Masked) (a : Fin (M.ℓ + 1) → ℤ) (g : Fin M.ℓ → ZMod M.q)

/-- The running number after `d` digits, from the masks and the phases at one place. -/
def run : ℕ → ℤ
  | 0 => 0
  | d + 1 => if h : d < M.ℓ then run d + M.B ^ d *
      (((((g ⟨d, h⟩).val : ℤ) - (M.q / M.B ^ (d + 1) : ℕ) * run d) % M.q - a ⟨d, by omega⟩) / (M.q / M.B : ℕ) % M.B) else run d
/-- The argument of call `d` modulo W, without its low two bits. -/
def blk (d : Fin (M.ℓ + 1)) : ℤ := (if h : d.val < M.ℓ then
  (((g ⟨d, h⟩).val : ℤ) - (M.q / M.B ^ (d.val + 1) : ℕ) * run M a g d) % M.q else run M a g M.ℓ) % M.width d / 4 * 4
/-- The number of blocks. -/
abbrev parts (d : Fin (M.ℓ + 1)) : ℕ := (M.width d).toNat / 4

theorem val_sub (x c : ℤ) (q : ℕ) [NeZero q] : ((((x : ZMod q).val : ℤ)) - c) % q = (x - c) % q := by
  rw [ZMod.val_intCast, Int.emod_sub_emod]
theorem run_eq {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) (i k) :
    ∀ d, M.running m φ d i k = run M (fun d => m d i k) (fun d => φ d i k) d
  | 0 => rfl
  | d + 1 => by
    rw [Masked.running, run]
    split_ifs
    · simp only [Digest.Poly.of_apply, val_sub, run_eq m φ i k d]
    · exact run_eq m φ i k d
theorem call_eq {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) (j : Calls M n) :
    call M m φ j = (blk M (fun d => m d j.2.1 j.2.2) (fun d => φ d j.2.1 j.2.2) j.1, m j.1 j.2.1 j.2.2) := by
  rw [call, blk, Masked.argument]
  split_ifs <;> simp only [Digest.Poly.of_apply, val_sub, run_eq]
variable {M g} in
theorem run_congr {g' : Fin M.ℓ → ZMod M.q} : ∀ n, (∀ d : Fin M.ℓ, d.val < n → g d = g' d) → run M a g n = run M a g' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [run, run, run_congr n fun d hd => h d (by omega)]
    split_ifs with e
    · rw [h ⟨n, e⟩ (by simp)]
    · rfl
variable {M g} in
theorem blk_congr {g' : Fin M.ℓ → ZMod M.q} (d : Fin (M.ℓ + 1)) (hd : d.val < M.ℓ) (h : ∀ d' : Fin M.ℓ, d'.val ≤ d → g d' = g' d') :
    blk M a g d = blk M a g' d := by
  rw [blk, blk, dif_pos hd, dif_pos hd, h _ le_rfl, run_congr a d fun d' e => h d' e.le]

theorem mean_update {K : Type} [Fintype K] [Nonempty K] {n : ℕ} (i : Fin n) (f : (Fin n → K) → ℝ≥0∞) :
    mean (unif (Fin n → K)) f = mean (unif (Fin n → K)) fun v => mean (unif K) fun x => f (update v i x) := by
  have e (f : (Fin n → K) → ℝ≥0∞) := (mean_unif_congr (Equiv.funSplitAt i K).symm f).symm
  have u (x y : K) (w) : update ((Equiv.funSplitAt i K).symm (y, w)) i x = (Equiv.funSplitAt i K).symm (x, w) := by
    funext j; by_cases h : j = i <;> simp [h]
  rw [e, e, mean_unif_prod, mean_unif_prod]
  simp only [u, mean_const]
  exact mean_comm _ _ _

variable {M} (h : M.logB + 2 ≤ M.logq)
include h
theorem shape : ∃ V, 0 < V ∧ M.q = 4 * (M.B * V) ∧ M.q / M.B = 4 * V := by
  obtain ⟨v, e⟩ := Nat.exists_eq_add_of_le h
  have : M.q = 4 * (M.B * 2 ^ v) := by rw [Masked.q, Masked.B, e]; ring
  exact ⟨2 ^ v, by positivity, this, by
    rw [this, mul_left_comm, Nat.mul_div_cancel_left _ (by unfold Masked.B; positivity)]⟩
theorem upto (F : Fin (M.ℓ + 1) → ℤ → ℝ≥0∞) : ∀ D ≤ M.ℓ, ∀ Φ : ℤ → ℝ≥0∞,
    mean (unif (Fin M.ℓ → ZMod M.q)) (fun x => (∏ d with d.val < D, F d (blk M a (g + 4 • x) d)) * Φ (run M a (g + 4 • x) D)) =
      (∏ d with d.val < D, av (parts M d) fun t => F d (4 * t)) * av (M.B ^ D) Φ
  | 0, _, Φ => by simp [run, av, interval]
  | D + 1, hD, Φ => by
    obtain ⟨V, hV, hq, hW⟩ := shape h
    have hB : 0 < M.B := by unfold Masked.B; positivity
    let j : Fin (M.ℓ + 1) := ⟨D, by omega⟩
    let i : Fin M.ℓ := ⟨D, hD⟩
    have s : (univ.filter fun d : Fin (M.ℓ + 1) => d.val < D + 1) = insert j (univ.filter fun d => d.val < D) := by
      ext d; simp [j, Fin.ext_iff]; omega
    have n : j ∉ univ.filter fun d : Fin (M.ℓ + 1) => d.val < D := by simp [j]
    have w : M.width j = 4 * V := by rw [Masked.width, if_pos (show j.val < M.ℓ from hD), hW]; push_cast; rfl
    have p : parts M j = V := by rw [parts, w]; omega
    have off (x : Fin M.ℓ → ZMod M.q) (v) (d : Fin M.ℓ) (hd : d.val < D) : (g + 4 • update x i v) d = (g + 4 • x) d := by
      simp [update_of_ne (show d ≠ i from fun e => by simp [e, i] at hd)]
    rw [mean_update i, s, prod_insert n, p, pow_succ', av_split hB (by positivity), mul_comm (av V _), mul_assoc]
    have := upto F D (by omega) fun y => av V (fun t => F j (4 * t)) * av M.B fun b => Φ (M.B ^ D * b + y)
    refine .trans (mean_congr _ fun x _ => ?_) (this.trans (congrArg _ ((mean_mul _ _ _).trans
      (congrArg _ ((mean_comm _ _ _).trans (by push_cast; rfl))))))
    rw [← digit hB hV hq (g i) ((M.q / M.B ^ (D + 1) : ℕ) * run M a (g + 4 • x) D) (a j) (F j) _, ← mean_mul]
    refine mean_congr _ fun v _ => ?_
    have r : run M a (g + 4 • update x i v) D = run M a (g + 4 • x) D := run_congr a D (off x v)
    have at_i : (g + 4 • update x i v) ⟨D, hD⟩ = g i + 4 • v := by simp [i]
    rw [prod_insert n, prod_congr rfl fun d hd => by
      rw [blk_congr a d (by simp at hd; omega) fun d' e => off x v d' (by simp at hd; omega)], run, dif_pos (show D < M.ℓ from hD), blk,
      dif_pos (show j.val < M.ℓ from hD), r, at_i, w, hW]
    push_cast
    rw [add_comm (run ..)]
    ring
/-- **The blocks at one place.** -/
theorem blocks (h' : 2 ≤ M.logB * M.ℓ) (F : Fin (M.ℓ + 1) → ℤ → ℝ≥0∞) :
    mean (unif (Fin M.ℓ → ZMod M.q)) (fun x => ∏ d, F d (blk M a (g + 4 • x) d)) = ∏ d, av (parts M d) fun t => F d (4 * t) := by
  obtain ⟨v, e⟩ := Nat.exists_eq_add_of_le h'
  have b : M.B ^ M.ℓ = 2 ^ v * 4 := by rw [Masked.B, ← pow_mul, e]; ring
  have w : M.width (Fin.last _) = (2 ^ v * 4 : ℕ) := by rw [Masked.width, if_neg (by simp), ← b]; push_cast; rfl
  have s (f : Fin (M.ℓ + 1) → ℝ≥0∞) : ∏ d, f d = (∏ d with d.val < M.ℓ, f d) * f (Fin.last _) := by
    rw [← prod_filter_mul_prod_filter_not univ fun d : Fin (M.ℓ + 1) => d.val < M.ℓ]
    congr 1
    rw [show univ.filter _ = {Fin.last M.ℓ} by ext d; simp [Fin.ext_iff]; omega, prod_singleton]
  simp only [s]
  have := upto a g h F M.ℓ le_rfl fun y => F (Fin.last _) (y % M.width (Fin.last _) / 4 * 4)
  refine .trans (mean_congr _ fun x _ => by rw [blk, dif_neg (by simp)]) (this.trans (congrArg _ ?_))
  rw [b, av_split (by positivity) (by norm_num), parts, w, Int.toNat_natCast, Nat.mul_div_cancel _ (by norm_num)]
  refine av_congr (by positivity) fun t t0 t1 => (av_congr (by norm_num) fun r r0 r1 => ?_).trans (av_const 4 _)
  rw [Int.emod_eq_of_lt (by positivity) (by push_cast at *; omega)]
  congr 1; push_cast at *; omega
end Vrf.Lattice.Rate.Pairs
