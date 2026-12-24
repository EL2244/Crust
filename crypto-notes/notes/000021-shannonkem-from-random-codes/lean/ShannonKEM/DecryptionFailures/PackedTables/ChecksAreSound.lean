import ShannonKEM.DecryptionFailures.PackedTables.Checks
import ShannonKEM.DecryptionFailures.Steps.BlockBounds
/-! This file proves that two Boolean checks are sound: if `all l f` returns true, then `f` holds
for every element of the list `l` (`all_ok`), and if `upto f n` returns true, then `f` holds for
every `i < n` (`upto_ok`). It also shows that `mn` computes the minimum of two natural numbers
(`mn_eq`). -/
noncomputable section
namespace ShannonKEM.ReedSolomon.Checks
open Classical Counting NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics
/-- If `all` succeeds, the test holds for every element of the list. -/
theorem all_ok {α : Type} {f : α → Bool} : ∀ l : List α, all l f = true → ∀ a ∈ l, f a = true
  | b :: l, h, a, q => by
    have h := (Bool.and_eq_true _ _).mp (show (f b && all l f) = true from h)
    exact (List.mem_cons.1 q).elim (fun e => e ▸ h.1) (all_ok l h.2 a)
/-- If `upto` succeeds, the test holds for every number below `n`. -/
theorem upto_ok {f : ℕ → Bool} : ∀ n, upto f n = true → ∀ i, i < n → f i = true
  | n + 1, h, i, q => by
    have h := (Bool.and_eq_true _ _).mp (show (f n && upto f n) = true from h)
    by_cases e : i = n
    · exact e ▸ h.1
    · exact upto_ok n h.2 i (by omega)
theorem mn_eq (a b : ℕ) : mn a b = min a b := by rw [mn, force_eq]; show a - (a - b) = _; omega
end ShannonKEM.ReedSolomon.Checks
