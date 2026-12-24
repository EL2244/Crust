import Mathlib
import Foundations.Math.Growth
import Foundations.Math.Log2

/-! Sequences of polylogarithmic growth. -/

noncomputable section

namespace Pke

open Filter

variable {f g : ℕ → ℕ} {α : ℝ}

/-- `f n` is bounded by a fixed power of the logarithm of `n` for all large `n`. -/
def Polylog (f : ℕ → ℕ) : Prop := ∃ b, ∀ᶠ n : ℕ in atTop, f n ≤ n.log2 ^ b

theorem Polylog.of_le (hf : Polylog f) (h : ∀ᶠ n in atTop, g n ≤ f n) : Polylog g :=
  hf.imp fun _ hb => (h.and hb).mono fun _ hn => hn.1.trans hn.2
/-- Evaluating a polynomially bounded sequence at the logarithm of the index gives a polylogarithmic sequence. -/
theorem UpExp.polylog_comp (hf : UpExp f α) : Polylog fun n => f n.log2 :=
  hf.exists_eventually_le_pow.imp fun _ => tendsto_log2.eventually
theorem Polylog.const (c : ℕ) : Polylog fun _ => c := (UpExp.const c).polylog_comp
theorem Polylog.add (hf : Polylog f) (hg : Polylog g) : Polylog fun n => f n + g n :=
  let ⟨a, ha⟩ := hf; let ⟨b, hb⟩ := hg
  ((UpExp.id.pow a).add_max (UpExp.id.pow b)).polylog_comp.of_le ((ha.and hb).mono fun _ h => add_le_add h.1 h.2)
theorem Polylog.mul (hf : Polylog f) (hg : Polylog g) : Polylog fun n => f n * g n :=
  let ⟨a, ha⟩ := hf; let ⟨b, hb⟩ := hg
  ⟨a + b, (ha.and hb).mono fun _ h => (Nat.mul_le_mul h.1 h.2).trans_eq (pow_add _ a b).symm⟩
theorem Polylog.pow (hf : Polylog f) (k : ℕ) : Polylog fun n => f n ^ k :=
  let ⟨a, ha⟩ := hf
  ⟨a * k, ha.mono fun _ h => (Nat.pow_le_pow_left h k).trans_eq (pow_mul _ a k).symm⟩
theorem UpExp.polylog_log2 (hf : UpExp f α) : Polylog fun n => (f n).log2 := by
  obtain ⟨k, hk⟩ := hf.exists_eventually_le_pow
  exact ((UpExp.id.add_const zero_le_one 1).mul (UpExp.const k)).polylog_comp.of_le
    (hk.mono fun _ => log2_le_of_le_pow)
theorem Polylog.upExp (hf : Polylog f) : UpExp f 0 := by
  obtain ⟨b, hb⟩ := hf
  simpa using (upExp_log_two.pow b).of_le (by simpa only [Nat.log2_eq_log_two] using hb)

end Pke
