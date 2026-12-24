import AnyHardCode.Calculus.Sizes.Soft
import AnyHardCode.Exponential.Layouts.Setting

/-! # The parameters of the derivation, for codes of length `n` -/

noncomputable section
namespace AnyHardCode
open Complexity

/-- At most `2^k` holes can be labeled in a field with `2^(k+1)` elements. -/
theorem Holes.exists_efficient {α : Type} {e : α → Tree} {P : α → Type} [∀ a, Fintype (P a)] [∀ a, Coded (P a)]
    [∀ a, DecidableEq (P a)] {k : α → ℕ} (hP : Listed e P) (hk : PTime e k) (small : PBound e fun a => 2 ^ (k a + 1))
    (few : ∀ a, Fintype.card (P a) ≤ 2 ^ k a) :
    ∃ H : ∀ a, Holes F2 (P a), Holes.Efficient e H ∧ ∀ a, (H a).E.dim = k a + 1 := by
  obtain ⟨E, hE, dim⟩ := Extension.exists_efficient (.const F2) hk.succ (fun _ => Nat.succ_pos _) small
  have room (a) (s : P a) : (allOf (P a)).idxOf s < (allOf (E a).K).length := by
    refine (idxOf_allOf_lt s).trans_le ((few a).trans ?_)
    simp [Module.card_fintype (E a).basis, dim, Nat.pow_le_pow_right]
  exact ⟨fun a => ⟨E a, fun s => (allOf (E a).K).get ⟨_, room a s⟩,
    fun s t h => idxOf_allOf_injective (congrArg Fin.val (nodup_allOf.injective_get h))⟩, ⟨hE, by by_parts⟩, dim⟩

namespace Exponential

/-- The exponent `logH` for which `h = 2^logH` is just above `√(q n)`, over a field with `q` elements. -/
@[efficient] def halfLog (q n : ℕ) : ℕ := Nat.log 2 (n * q) / 2 + 1

/-- The number of cells. -/
def cells (logH : ℕ) : ℕ := Fintype.card (Cell (2 ^ logH) logH)

/-- About `log² n`. Each column of a random layout is free with probability one in this many. -/
@[efficient] def rarity (logH : ℕ) : ℕ := (logH + 2) ^ 2

instance (logH : ℕ) : NeZero (rarity logH) := ⟨by simp [rarity]⟩

theorem lt_two_pow_halfLog (q n : ℕ) : n * q < 2 ^ (2 * halfLog q n) :=
  (Nat.lt_pow_succ_log_self one_lt_two _).trans_le (Nat.pow_le_pow_right two_pos (by unfold halfLog; omega))

theorem two_pow_halfLog_le (q n : ℕ) : 2 ^ (2 * halfLog q n) ≤ 4 * (n * q + 1) :=
  calc _ ≤ 2 ^ (Nat.log 2 (n * q) + 2) := Nat.pow_le_pow_right two_pos (by unfold halfLog; omega)
    _ ≤ _ := by rw [pow_add]; linarith [Nat.pow_log_le_add_one 2 (n * q)]

/-- A power of `h` is polynomial in `n`. -/
theorem pbound_two_pow {α : Type} {e : α → Tree} {n k : α → ℕ} (q C : ℕ) (hn : PTime e n)
    (le : ∀ a, k a ≤ C * (2 * halfLog q (n a))) : PBound e fun a => 2 ^ k a :=
  .two_pow_of_le_mul (.of_le (n := fun a => 4 * (n a * q + 1)) (by polytime) fun _ => two_pow_halfLog_le ..) C le

theorem ptime_root (q : ℕ) : PTime enc fun n => 2 ^ halfLog q n := by
  have := pbound_two_pow (k := halfLog q) q 1 PTime.self fun _ => by omega
  polytime

theorem listed_cells (q : ℕ) : Listed enc fun n => Cell (2 ^ halfLog q n) (halfLog q n) := by
  have := ptime_root q
  by_parts

@[ptime] theorem ptime_cells {α : Type} {e : α → Tree} {n : α → ℕ} {q : ℕ} (hn : PTime e n) :
    PTime e fun a => cells (halfLog q (n a)) := (PTime.fintypeCard (listed_cells q)).pull n hn

variable (F : Type) [Field F] [Fintype F]

local notation "q" => Fintype.card F

/-- `n = Õ(h²)`. -/
theorem soft_length : Soft (halfLog q) (fun n => n) fun n => 2 * halfLog q n :=
  Soft.two_pow.of_le fun n => (Nat.le_mul_of_pos_right n Fintype.card_pos).trans (lt_two_pow_halfLog ..).le

variable [Coded F]

/-- A code takes `Õ(h⁴)` bits. -/
theorem soft_width_code : Soft (halfLog q) (fun n => width (Code F n)) fun n => 4 * halfLog q n :=
  have length := soft_length F
  ((length.mul' ((length.mul (.const (width F + 1))).add (.const' 2))).add (.const' 1)).of_le fun n =>
    width_le fun x => by
      simpa [codeLength_eq]
        using Submodule.size_enc_le (fun c : F => (codeLength_eq c).ge.trans (codeLength_le_width c)) x

/-- A frame for each length, for cells with at most `rarity^k` options, is computed in polynomial time. -/
theorem exists_frames [DecidableEq F] (k : ℕ) :
    ∃ (c : ℕ) (R : ∀ n, Frame F c n (cells (halfLog q n)) (rarity (halfLog q n) ^ k)), (∀ n, (R n).logH = halfLog q n) ∧
      (PTime enc fun n => (R n).h) ∧ (PTime enc fun n => (R n).number) ∧ Holes.Efficient enc fun n => (R n).holes := by
  have points (n) : Fintype.card (Point F n) < 2 ^ (2 * halfLog q n) := by
    grw [Fintype.card_prod, Fintype.card_fin, Fintype.card_units, Nat.sub_le]
    exact lt_two_pow_halfLog ..
  obtain ⟨holes, labels, dim⟩ := Holes.exists_efficient (e := enc) (P := Point F) (k := fun n => 2 * halfLog q n)
    (by by_parts) (by by_parts) (pbound_two_pow (Fintype.card F) 2 .self fun _ => by unfold halfLog; omega)
    fun n => (points n).le
  obtain ⟨number, numbering, -⟩ := (listed_cells (Fintype.card F)).exists_equivFin
  obtain ⟨c, objects⟩ := (soft_width_code F).exists_le
  exact ⟨c + 2 * k + 2, fun n =>
    { h := 2 ^ halfLog q n, logH := halfLog q n, h_eq := rfl, number := number n, holes := holes n
      few_points := by rw [← pow_add, ← two_mul]; exact points n
      small_field := le_trans (b := (halfLog q n + 2) ^ 2) (by rw [dim]; nlinarith) (by gcongr <;> omega)
      small_cells := by rw [rarity, ← pow_mul]; gcongr <;> omega
      small_objects := (objects n).trans (by gcongr <;> omega) }, fun _ => rfl, ptime_root _, numbering, labels⟩

end Exponential

end AnyHardCode
