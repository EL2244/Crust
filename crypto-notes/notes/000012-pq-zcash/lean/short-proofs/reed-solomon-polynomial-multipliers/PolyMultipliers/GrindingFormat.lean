import PolyMultipliers.RandomOracleKnowledge
/-! Every protocol has a format that meets the grinding bound at any ε and grinds no more than it must. -/
open Finset
open scoped Classical NNReal
namespace PolyMultLevels.Grinding
variable {Tr Lab : Type} [Fintype Lab] {b : ℕ}

/-- Blocks of m numbers, one block for each challenge. -/
noncomputable def block (m : ℕ) (Ch : Type) [Fintype Ch] (x : Fin (2 ^ b)) : Option Ch :=
  if h : x.1 < m * Fintype.card Ch then some ((Fintype.equivFin Ch).symm ⟨x.1 / m, Nat.div_lt_of_lt_mul h⟩)
  else none

/-- The share of answers that may decode in a round with error ε'. -/
noncomputable def share (ε ε' : ℝ≥0) : ℝ≥0 := if ε' ≤ ε then 1 else ε / ε'

noncomputable def size (ε ε' : ℝ≥0) (b : ℕ) (Ch : Type) [Fintype Ch] : ℕ :=
  ⌊share ε ε' * 2 ^ b / Fintype.card Ch⌋₊

/-- Message i of a round is entry i + 1 of the string; the other entries hold a root and a nonce. -/
noncomputable def format (Lab : Type) (ε : ℝ≥0) (b : ℕ) :
    (π : Proto Tr) → ℕ → π.Format (ℕ → ℕ) (Lab × Fin (2 ^ b))
  | .done _, _ => ()
  | .send Msg next, i => (fun s => if h : Countable Msg then @Encodable.decode _ (.ofCountable Msg) (s (i + 1))
      else none, fun m => format Lab ε b (next m) (i + 1))
  | @Proto.coin _ ε' Ch _ next, _ => (fun a => block (size ε ε' b Ch) Ch a.2, fun c => format Lab ε b (next c) 0)

lemma size_le (ε ε' : ℝ≥0) (Ch : Type) [Fintype Ch] :
    (size ε ε' b Ch * Fintype.card Ch / 2 ^ b : ℝ≥0) ≤ share ε ε' := by
  rcases eq_or_ne (Fintype.card Ch : ℝ≥0) 0 with h | h
  · simp [h]
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ (pos_iff_ne_zero.2 h)]
  exact Nat.floor_le zero_le

lemma block_prob (m : ℕ) {Ch : Type} [Fintype Ch] (c : Ch) :
    Pr (fun x : Fin (2 ^ b) => block m Ch x = some c) ≤ m / 2 ^ b := by
  refine (Pr_le_of_card (n := m) ?_).trans (by simp)
  refine (card_le_card_of_injOn (t := range m) (fun x => x.1 % m) (fun x hx => ?_) fun x hx y hy e => ?_).trans
    (by simp)
  · replace hx : block m Ch x = some c := by simpa using mem_coe.1 hx
    unfold block at hx
    split_ifs at hx with h
    exact mem_coe.2 (mem_range.2 (Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h))))
  · replace hx : block m Ch x = some c := by simpa using mem_coe.1 hx
    replace hy : block m Ch y = some c := by simpa using mem_coe.1 hy
    unfold block at hx hy
    split_ifs at hx hy
    have := Fin.mk.inj ((Fintype.equivFin Ch).symm.injective
      ((Option.some.inj hx).trans (Option.some.inj hy).symm))
    exact Fin.ext (by rw [← Nat.div_add_mod x.1 m, ← Nat.div_add_mod y.1 m, this]; exact congrArg _ e)

theorem format_ground (ε : ℝ≥0) (π : Proto Tr) (i : ℕ) : π.Ground ε (format Lab ε b π i) := by
  induction π generalizing i with
  | done _ => trivial
  | send _ _ ih => exact fun m => ih m _
  | coin ε' Ch next ih =>
    refine ⟨⟨size ε ε' b Ch * Fintype.card Ch / 2 ^ b, ?_, fun c => ?_⟩, fun c => ih c _⟩
    · have : share ε ε' * ε' ≤ ε := by
        unfold share
        split_ifs with h
        · simpa using h
        · exact (div_mul_cancel₀ _ fun e => h (e.trans_le zero_le)).le
      exact_mod_cast (mul_le_mul_left (size_le ε ε' Ch) _).trans this
    · have hc : (Fintype.card Ch : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨c⟩).ne'
      refine (Pr_prod_le' (by positivity) fun _ => block_prob _ c).trans_eq ?_
      push_cast; field_simp

/-- An answer decodes with probability at least min(1, ε/ε') - |Ch|/2^b. -/
theorem format_success (ε ε' : ℝ≥0) (Ch : Type) [Fintype Ch] [Nonempty Ch] :
    (share ε ε' : ℝ) - Fintype.card Ch / 2 ^ b ≤
      Pr fun x : Fin (2 ^ b) => (block (size ε ε' b Ch) Ch x).isSome := by
  have hc : (0 : ℝ≥0) < Fintype.card Ch := by exact_mod_cast Fintype.card_pos
  have h1 : share ε ε' ≤ 1 := by
    unfold share
    split_ifs with h
    · rfl
    · exact div_le_one_of_le₀ (not_le.1 h).le zero_le
  have h2 : size ε ε' b Ch * Fintype.card Ch ≤ 2 ^ b := by
    have := (size_le (b := b) ε ε' Ch).trans h1
    rw [div_le_one (by positivity)] at this
    exact_mod_cast this
  rw [Pr_congr (F := fun x : Fin (2 ^ b) => x.1 < size ε ε' b Ch * Fintype.card Ch) fun x => by
    unfold block; split_ifs with hx <;> simp [hx]]
  have h3 : #{x : Fin (2 ^ b) | x.1 < size ε ε' b Ch * Fintype.card Ch} = size ε ε' b Ch * Fintype.card Ch :=
    Fin.card_filter_val_lt.trans (min_eq_right h2)
  have h4 : share ε ε' * 2 ^ b ≤ (size ε ε' b Ch + 1) * Fintype.card Ch :=
    (div_le_iff₀ hc).1 (Nat.lt_floor_add_one _).le
  have h5 : (share ε ε' : ℝ) * 2 ^ b ≤ (size ε ε' b Ch + 1) * Fintype.card Ch := by exact_mod_cast h4
  have h6 : (Pr fun x : Fin (2 ^ b) => x.1 < size ε ε' b Ch * Fintype.card Ch) =
      (size ε ε' b Ch * Fintype.card Ch : ℕ) / 2 ^ b := by
    unfold Pr
    congr 1
    · norm_cast; convert h3
    · simp
  rw [h6, sub_le_iff_le_add]
  push_cast
  rw [← add_div, le_div_iff₀ (by positivity)]
  linarith
#print axioms format_ground
#print axioms format_success
end PolyMultLevels.Grinding
