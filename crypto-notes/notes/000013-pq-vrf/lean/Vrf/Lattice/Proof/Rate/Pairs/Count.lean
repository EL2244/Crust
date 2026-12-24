import Common.Tools.Mean
import Mathlib.Data.ZMod.Basic
/-! # Averages over the integers below n -/
noncomputable section
namespace Vrf.Lattice.Rate.Pairs
open Classical Common
open scoped ENNReal

/-- The mean of `f` over 0, …, n - 1. -/
def av (n : ℕ) (f : ℤ → ℝ≥0∞) : ℝ≥0∞ := mean (interval 0 (n - 1)) f
theorem av_fin (n : ℕ) [NeZero n] (f : ℤ → ℝ≥0∞) : av n f = mean (unif (Fin n)) fun v => f v.val := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  simp [av, interval]
theorem av_congr {n : ℕ} (h : 0 < n) {f g : ℤ → ℝ≥0∞} (e : ∀ a : ℤ, 0 ≤ a → a < n → f a = g a) : av n f = av n g := by
  have : NeZero n := ⟨h.ne'⟩
  rw [av_fin, av_fin]
  exact mean_congr _ fun v _ => e _ (by positivity) (by exact_mod_cast v.2)
theorem av_const (n : ℕ) (c : ℝ≥0∞) : av n (fun _ => c) = c := mean_const _ _
theorem av_split {N V : ℕ} (hN : 0 < N) (hV : 0 < V) (f : ℤ → ℝ≥0∞) :
    av (N * V) f = av N fun a => av V fun b => f (V * a + b) := by
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero V := ⟨hV.ne'⟩
  simp only [av_fin]
  rw [← mean_unif_prod (fun x : Fin N × Fin V => f (V * x.1.val + x.2.val)), ← mean_unif_congr finProdFinEquiv]
  exact mean_congr _ fun x _ => by simp [add_comm]
theorem av_zmod (q : ℕ) [NeZero q] (f : ℤ → ℝ≥0∞) : mean (unif (ZMod q)) (fun x => f x.val) = av q f := by
  rw [av_fin, ← mean_unif_congr (ZMod.finEquiv q).toEquiv]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rfl
theorem av_shift {B : ℕ} (h : 0 < B) (c : ℤ) (G : ℤ → ℝ≥0∞) : av B (fun a => G ((a + c) % B)) = av B G := by
  have : NeZero B := ⟨h.ne'⟩
  rw [← av_zmod, ← av_zmod, ← mean_unif_equiv (Equiv.addRight (c : ZMod B)) fun x => G x.val]
  exact mean_congr _ fun x _ => by rw [← ZMod.val_intCast]; simp

/-- One digit: under a uniform multiple of 4, the block of the argument and the digit are uniform and independent. -/
theorem digit {q B V : ℕ} [NeZero q] (hB : 0 < B) (hV : 0 < V) (hq : q = 4 * (B * V)) (g : ZMod q) (c m : ℤ) (F G : ℤ → ℝ≥0∞) :
    mean (unif (ZMod q)) (fun x => let u := (((g + 4 • x).val : ℤ) - c) % q
      F (u % (4 * V) / 4 * 4) * G ((u - m) / (4 * V) % B)) = av V (fun t => F (4 * t)) * av B G := by
  set h : ℤ := (g.val - c) % q
  have q0 : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have hq' : (q : ℤ) = 4 * (B * V) := by exact_mod_cast hq
  have V0 : (0 : ℤ) < V := by exact_mod_cast hV
  let Φ (u : ℤ) := F (u % (4 * V) / 4 * 4) * G ((u - m) / (4 * V) % B)
  have e (x : ZMod q) : (((g + 4 • (x - (h / 4 : ℤ))).val : ℤ) - c) % q = (h % 4 + 4 * x.val) % q := by
    rw [← Int.ModEq, ← ZMod.intCast_eq_intCast_iff, Int.emod_def h 4]
    push_cast
    simp only [h, ZMod.intCast_mod, ZMod.natCast_val, ZMod.cast_id', id]
    push_cast
    simp only [nsmul_eq_mul]
    ring
  have r0 : 0 ≤ h % 4 := Int.emod_nonneg _ (by norm_num)
  have r4 : h % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  generalize h % 4 = r at e r0 r4
  rw [← mean_unif_equiv (Equiv.subRight ((h / 4 : ℤ) : ZMod q))]
  simp only [Equiv.subRight_apply, e]
  rw [av_zmod q fun x => Φ ((r + 4 * x) % q)]
  conv_lhs => rw [show av q = av (4 * (B * V)) by rw [← hq]]
  rw [av_split (by norm_num) (by positivity)]
  refine (av_congr (by norm_num) fun k _ _ => ?_).trans (av_const 4 _)
  rw [av_split hB hV]
  have step (a : ℤ) (a0 : 0 ≤ a) (a1 : a < B) (t : ℤ) (t0 : 0 ≤ t) (t1 : t < V) :
      Φ ((r + 4 * ((B * V : ℕ) * k + (V * a + t))) % q) = F (4 * t) * G ((a + (r + 4 * t - m) / (4 * V)) % B) := by
    have u : (r + 4 * ((B * V : ℕ) * k + (V * a + t))) % q = r + 4 * t + 4 * V * a := by
      rw [show r + 4 * ((B * V : ℕ) * k + (V * a + t)) = r + 4 * t + 4 * V * a + q * k by rw [hq']; push_cast; ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by rw [hq']; nlinarith)]
    simp only [Φ, u]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by omega), show (r + 4 * t) / 4 * 4 = 4 * t by omega,
      show r + 4 * t + 4 * V * a - m = r + 4 * t - m + 4 * V * a by ring, Int.add_mul_ediv_left _ _ (by positivity), add_comm _ a]
  refine (av_congr hB (g := fun a => av V fun t => F (4 * t) * G ((a + (r + 4 * t - m) / (4 * V)) % B))
    fun (a : ℤ) a0 a1 => av_congr hV (step a a0 a1)).trans ?_
  unfold av
  rw [mean_comm, ← mean_mul_const]
  exact mean_congr _ fun t _ => by rw [mean_mul]; exact congrArg _ (av_shift hB _ G)
end Vrf.Lattice.Rate.Pairs
