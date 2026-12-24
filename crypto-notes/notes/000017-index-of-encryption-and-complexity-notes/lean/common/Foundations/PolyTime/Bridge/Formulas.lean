import Foundations.Bridge.Circuit
import Foundations.PolyTime.Bridge.PolyTime
import Foundations.PolyTime.Circuit.Threshold

/-! Concerns the code length of a formula of given depth on n inputs with fan-in m. -/

noncomputable section

namespace Pke.Unif

open Notions

universe u

/-- The code length of a formula of the given depth on `n` inputs with fan-in `m`. -/
def codeLength (n m : ℕ) : ℕ → ℕ
  | 0 => n + 1
  | d + 1 => m + 2 + m * codeLength n m d

theorem length_code {n m d : ℕ} (φ : Threshold (Fin n) m d) : φ.code.length = codeLength n m d := by
  induction φ with
  | leaf i c => simp [Threshold.code, codeLength]
  | gate θ g ih => simp [Threshold.code, codeLength, Function.comp_def, ih, -List.ofFn_succ]

theorem codeLength_lt (n m d : ℕ) : codeLength n m d < (n + 2) * (m + 2) ^ d := by
  induction d with
  | zero => simp [codeLength]
  | succ d ih =>
    have : 2 * 1 ≤ (n + 2) * (m + 2) ^ d := Nat.mul_le_mul (Nat.le_add_left ..) (Nat.one_le_pow _ _ (by omega))
    have := Nat.mul_le_mul_left m ih
    rw [codeLength, pow_succ, ← mul_assoc]
    nlinarith

variable {α : Type u} {e : α → Tree} {n m : α → ℕ}

theorem PTime.codeLength {d : α → ℕ} (hn : PTime e n) (hm : PTime e m) (hd : PTime e d)
    (bd : PBound e fun a => (m a + 2) ^ d a) : PTime e fun a => codeLength (n a) (m a) (d a) :=
  .natRecurrence (σ := fun a => Unif.codeLength (n a) (m a)) (f := fun a _ l => m a + 2 + m a * l) (fun _ _ _ => rfl)
    hd hn.succ (by ptime) ((hn.pbound.add (.const 2)).mul bd) fun _ _ hi =>
      (codeLength_lt ..).le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi))

end Pke.Unif
