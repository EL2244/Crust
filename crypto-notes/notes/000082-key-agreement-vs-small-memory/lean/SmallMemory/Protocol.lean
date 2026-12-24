import SmallMemory.Statements
import Shared.Probability.Basic

/-!
# Alice can always decrypt

Basic facts about the parameters and the inputs of the hash, and the correctness of Construction 4.2.
-/

noncomputable section
namespace SmallMemory
open Complexity Cryptography
variable {n h : ℕ}

/-! ## Parameters -/

theorem N_pos (n : ℕ) : 0 < N n := by unfold N; positivity

theorem N_rpow (n : ℕ) (x : ℝ) : N n ^ x = (2 : ℝ) ^ (n * x) := by
  rw [N, Real.rpow_mul (by norm_num), Real.rpow_natCast]

@[simp] theorem size_zero : size n h 0 = 2 ^ n := by simp [size]

theorem size_succ (t : ℕ) : size n h (t + 1) = size n h t + spare n h := by unfold size; ring

theorem two_pow_le_size (t : ℕ) : 2 ^ n ≤ size n h t := Nat.le_add_right _ _

theorem size_le_size_succ (t : ℕ) : size n h t ≤ size n h (t + 1) := size_succ t ▸ Nat.le_add_right _ _

/-- All the spare names together are at most a fraction `1 / V` of `N`. -/
theorem mul_spare_le {t : ℕ} (ht : t ≤ h + 1) : n * 4 ^ h * (t * spare n h) ≤ 2 ^ n :=
  calc n * 4 ^ h * (t * spare n h) ≤ n * 4 ^ h * ((h + 1) * spare n h) := by gcongr
    _ ≤ 2 ^ n := by rw [← mul_assoc]; exact Nat.mul_div_le _ _

theorem size_le {t : ℕ} (ht : t ≤ h + 1) : size n h t ≤ 2 ^ (n + 1) := by
  have : t * spare n h ≤ 2 ^ n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [spare]
    · exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (mul_spare_le ht)
  unfold size
  omega

theorem width_eq {t : ℕ} (ht : t < h) : width n h t = 4 * width n h (t + 1) := by
  rw [width, width, show h - t = h - (t + 1) + 1 by omega]
  ring

@[simp] theorem width_top : width n h h = n := by simp [width]

theorem width_le (t : ℕ) : width n h t ≤ n * 4 ^ h :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

theorem child_lt_width {t v : ℕ} (ht : t < h) (hv : v < width n h (t + 1)) (ℓ : Fin 4) : 4 * v + ℓ < width n h t := by
  rw [width_eq ht]
  omega

/-! ## Tuples are encoded injectively -/

theorem tuple_injective {l l' : List (Word n)} (same : l.length = l'.length) (fits : l.length ≤ n + 8)
    (e : tuple l = tuple l') : l = l' :=
  List.ext_getElem same fun i hi hi' => by simpa [tuple, hi, hi'] using congrFun e ⟨i, by omega⟩

/-! ## What Alice holds -/

variable (H : Hash n) (S : Secrets n h) (choices : Choices n h)

/-- `i_v`, the row that Alice decrypts. -/
def aliceRow : (t v : ℕ) → ZMod (size n h t)
  | 0, v => if hv : v < width n h 0 then choices ⟨v, hv⟩ else 0
  | t + 1, v => S.name t (4 * v) (aliceRow t (4 * v))

/-- The name in that row. -/
def aliceName (t v : ℕ) : ZMod (size n h (t + 1)) := S.name t v (aliceRow S choices t v)

/-- Whoever has the tokens in the valid input of a row can read its content. -/
theorem decrypt_table {t v : ℕ} (ht : t ≤ h) {d : Fin 4 → ZMod (size n h t)} {i : ZMod (size n h t)} {tokens : List (Word n)}
    (valid : rowInput t v i.val tokens = S.validInput t v d i) :
    decrypt H t v (S.table H t v d) i tokens = (S.name t v i, S.token t v (S.name t v i)) := by
  have fits : (S.name t v i).val < 2 ^ (n + 1) := (ZMod.val_lt _).trans_le (size_le (by omega))
  simp [decrypt, Secrets.table, valid, Secrets.content, num_bin fits]

theorem held_eq {t : ℕ} (ht : t ≤ h) (v : ℕ) :
    held H S choices t v = (aliceName S choices t v, S.token t v (aliceName S choices t v)) := by
  induction t generalizing v with
  | zero => exact decrypt_table H S ht rfl
  | succ t ih =>
    simp only [held, ih (by omega)]
    exact decrypt_table H S ht (by simp only [Secrets.validInput, add_sub_cancel])

theorem offsets_succ {t : ℕ} (ht : t ≤ h) (v : ℕ) (ℓ : Fin 4) :
    offsets H S choices (t + 1) v ℓ = aliceName S choices t (4 * v + ℓ) - aliceName S choices t (4 * v) := by
  simp only [offsets, held_eq H S choices ht]

theorem aliceKey_eq_bobKey : (outcome H S choices).aliceKey = (outcome H S choices).bobKey := by
  simp only [outcome, Secrets.rootInput, held_eq H S choices le_rfl]

theorem mem_support_construction {H : Hash n} {o : Outcome (Transcript n h) (Output n)} :
    o ∈ (construction n h H).support ↔ ∃ z choices, o = outcome H (.ofSeed H z) choices := by
  simp [construction]

theorem agreement : Agreement := fun n h H o ho => by
  obtain ⟨z, choices, rfl⟩ := mem_support_construction.1 ho
  exact aliceKey_eq_bobKey H _ choices

end SmallMemory
