import MerklePuzzles.Graphs.Cuts.Numerals

/-!
# The verifier can add up long weights, compare them, and reduce them modulo a short number

The weights do not fit in a word. A `Numeral h K` has `h` binary places, and a digit may be as large as `K`.
-/

noncomputable section
namespace MaxCutOneWay.Verifier
open MerklePuzzles MerklePuzzles.Cuts Finset

section
variable {m h K : ℕ}

/-- The weight of a cut, added up digit by digit and without carrying. -/
def sumDigits (f : Terms m (Numeral h K)) (x : Fin m → Fin 2) : Numeral h (m * m * K) := fun l =>
  ⟨∑ u, ∑ v, (f u v (x u) (x v) l).val, Nat.lt_succ_of_le (sum_pairs_le fun _ _ => Fin.is_le _)⟩

theorem total_values (f : Terms m (Numeral h K)) (x : Fin m → Fin 2) : total (values f) x = value (sumDigits f x) := by
  simp only [value, sumDigits, total, values, sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin h)))]
  exact sum_congr rfl fun u _ => sum_comm

theorem value_lt_two_pow (d : Numeral h K) {H : ℕ} (le : h * K + h ≤ H) : value d < 2 ^ H :=
  calc value d ≤ h * K * 2 ^ h := (value_le d).trans (mul_assoc ..).ge
    _ < 2 ^ (h * K) * 2 ^ h := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ ≤ 2 ^ H := (pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos le)

end

variable [Scale] [Model] {X : ℕ → Type} [∀ N, Stored (X N)] {m h h' K K' M : ℕ → ℕ} [Param h]

@[locality] theorem local_sumDigits [Param m] [Small m] {f : ∀ N, X N → Terms (m N) (Numeral (h N) (K N))}
    {cut : ∀ N, X N → Fin (m N) → Fin 2} (hf : Local f) (hcut : Local cut) :
    Local fun N x => sumDigits (f N x) (cut N x) := by
  unfold sumDigits
  locality

variable [Small h] {d : ∀ N, X N → Numeral (h N) (K N)} {d' : ∀ N, X N → Numeral (h' N) (K' N)}

theorem local_value_mod {ξ : ℝ} [Grows M ξ] {r : ∀ N, X N → Fin (M N)} (hd : Local d := by locality)
    (hr : Local r := by locality) : Local fun N x => value (d N x) % ((r N x).val + 1) :=
  ((local_remainder (Q := M) (h := h) (K := K)).comp (hr.pair hd)).fin_val

/-- To compare two numerals, carry and compare their bits. -/
theorem local_value_eq [Param h'] [Small h'] [Param K] [Small K] [Param K'] [Small K'] (hd : Local d := by locality)
    (hd' : Local d' := by locality) : Local fun N x => value (d N x) = value (d' N x) := by
  obtain ⟨H, _, _, enough⟩ : ∃ H, Param H ∧ Small H ∧ ∀ N, h N * K N + h N ≤ H N ∧ h' N * K' N + h' N ≤ H N :=
    ⟨fun N => h N * K N + h N + (h' N * K' N + h' N), inferInstance, inferInstance,
      fun _ => ⟨Nat.le_add_right .., Nat.le_add_left ..⟩⟩
  have := local_testBit (h := h) (K := K) (b := H)
  have := local_testBit (h := h') (K := K') (b := H)
  have bits : Local fun N x => ∀ i : Fin (H N), (value (d N x)).testBit i.val = (value (d' N x)).testBit i.val := by
    locality
  refine bits.of_iff fun N x => ⟨fun same => Nat.eq_of_testBit_eq fun i => ?_, fun same i => by rw [same]⟩
  rcases lt_or_ge i (H N) with lt | ge
  · exact same ⟨i, lt⟩
  · rw [Nat.testBit_lt_two_pow (value_lt_two_pow _ ((enough N).1.trans ge)),
      Nat.testBit_lt_two_pow (value_lt_two_pow _ ((enough N).2.trans ge))]

end MaxCutOneWay.Verifier
