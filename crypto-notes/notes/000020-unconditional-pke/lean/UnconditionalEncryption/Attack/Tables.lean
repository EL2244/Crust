import UnconditionalEncryption.Attack.FromTables
import UnconditionalEncryption.Estimates
import Shared.Complexity.DataMovement.Sorting

/-!
# Making all the look-ups by sorting

This is the first half of Proposition 15.1. Sorting a database together with its look-ups costs `O(w)` gates for each bit, and
the word lengths add up to less than `2p`. So all the tables cost `O(p)` times as much as the look-ups of one word length have
bits. The paper sorts with the network of Ajtai, Komlós and Szemerédi. We take a simpler circuit of the same size from the shared
library, which sorts by finding medians.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset
set_option synthInstance.maxSize 2048

/-- All the words that the look-ups of one word length ask for. -/
theorem Layout.hasCirc_fetch : ∃ C, ∀ {k : ℕ} (Λ : Layout k) (Cell : Type) [Fintype Cell],
    Λ.groupSize * (Fintype.card Cell * Λ.perCell) = 2 ^ Λ.v →
    HasCirc (fun (x : Λ.Data Cell) (q : (Fin k × Cell) × Fin Λ.perCell) => x.1 (Λ.group q.1.1) (x.2 q).1)
      (C * ((Λ.v + 1) * (Λ.v + Λ.w + 1)) * (k * Fintype.card Cell * Λ.perCell)) := by
  obtain ⟨C, lookups⟩ := exists_hasCirc_lookups
  refine ⟨C, fun {k} Λ Cell _ perGroup => ?_⟩
  -- Number the executions of a group, and then its look-ups.
  let member : Fin Λ.groups × Fin Λ.groupSize ≃ Fin k := finProdFinEquiv.trans (finCongr Λ.split)
  have group_eq (i : Fin k) : Λ.group i = (member.symm i).1 := rfl
  have number : (Fin Λ.groupSize × Cell) × Fin Λ.perCell ≃ Fin (2 ^ Λ.v) :=
    Fintype.equivFinOfCardEq (by simpa [mul_assoc] using perGroup)
  let lookup (g : Fin Λ.groups) (i : Fin (2 ^ Λ.v)) :=
    ((member (g, (number.symm i).1.1), (number.symm i).1.2), (number.symm i).2)
  have byGroup : HasCirc (fun (x : Λ.Data Cell) g i => x.1 g (x.2 (lookup g i)).1) _ :=
    .pi_const fun g => (lookups Λ.v Λ.w).comp_proj (f := fun x : Λ.Data Cell => (x.1 g, fun i => (x.2 (lookup g i)).1))
      (by fun_prop)
  have ungroup : IsProj fun (y : Fin Λ.groups → Fin (2 ^ Λ.v) → Str Λ.w) (q : (Fin k × Cell) × Fin Λ.perCell) =>
      y (Λ.group q.1.1) (number (((member.symm q.1.1).2, q.1.2), q.2)) := by fun_prop
  refine ((ungroup.comp_circ byGroup).congr fun x => by simp [lookup, group_eq]).mono (le_of_eq ?_)
  have total : k * Fintype.card Cell * Λ.perCell = Λ.groups * 2 ^ Λ.v := by rw [← perGroup, ← mul_assoc, Λ.split, mul_assoc]
  rw [Fintype.card_fin, total]
  ring

variable {ℓ c₀ n p : ℕ} {D : Design ℓ}

/-- The word lengths are distinct powers of two. -/
theorem Design.IsStandard.sum_wordLengths_le (std : D.IsStandard c₀ n p) (pos : 0 < p) : ∑ j, (D.layout j).w ≤ 2 * p := by
  have exponent (j) : ∃ i ≤ Nat.log 2 p, (D.layout j).w = 2 ^ i := by
    obtain ⟨⟨i, eq⟩, -, le⟩ := (std.w_iff _).1 ⟨j, rfl⟩
    exact ⟨i, Nat.le_log_of_pow_le one_lt_two (eq ▸ le), eq⟩
  choose i le eq using exponent
  calc ∑ j, (D.layout j).w = ∑ i ∈ univ.image i, 2 ^ i := by
        rw [sum_image fun j _ j' _ same => std.w_injective (by simp only [eq, same])]
        exact sum_congr rfl fun j _ => eq j
    _ ≤ 2 ^ (Nat.log 2 p + 1) := (Nat.geomSum_lt le_rfl (forall_mem_image.2 fun j _ => Nat.lt_succ_of_le (le j))).le
    _ ≤ 2 * p := by grw [pow_succ', Nat.pow_log_le_self 2 pos.ne']

/-- The look-ups of word length `w` cost `O(w)` gates for each of their `k N ν` bits. -/
theorem hasCirc_cell (c₀ : ℕ) : ∃ C, ∀ {ℓ n p : ℕ} (D : Design ℓ), D.IsStandard c₀ n p → ∀ j,
    HasCirc (fun x : (D.layout j).Data D.protocol.Cell => (D.layout j).cell x)
      (C * (D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N) * (D.layout j).w) := by
  obtain ⟨C, fetch⟩ := Layout.hasCirc_fetch
  refine ⟨C * (extraAddressBits c₀ + 3) ^ 2 + 3, fun D std j => ?_⟩
  have sums : HasCirc (fun (x : (D.layout j).Data D.protocol.Cell × (D.Cells × Fin (D.layout j).perCell → Str (D.layout j).w))
      (c : D.Cells) => ∑ q, ∑ i, x.2 (c, q) i * (x.1.2 (c, q)).2 i) _ :=
    .pi_const fun c => .sum _ fun q _ => .sum _ fun i _ => IsProj.op (· * ·) (by fun_prop) (by fun_prop)
  refine ((fetch (D.layout j) D.protocol.Cell (D.protocol.card_cell ▸ std.groupSize_eq j)).share sums).mono ?_
  have pos := std.w_pos j
  rw [Fintype.card_prod (Fin D.k), D.protocol.card_cell, ← std.perCell_eq j]
  simp only [len_F2, card_univ, Fintype.card_fin]
  rw [std.v_eq]
  generalize (D.layout j).w = w at pos
  generalize extraAddressBits c₀ = g
  have le_mul := Nat.le_mul_of_pos_right g pos
  calc _ = (C * ((w + g + 1) * (w + g + w + 1)) + (2 * w + 1) * 1) * (D.k * D.protocol.N * (D.layout j).perCell) := by ring
    _ ≤ (C * ((g * w + 3 * w) * (g * w + 3 * w)) + 3 * w * w) * (D.k * D.protocol.N * (D.layout j).perCell) := by
        gcongr (C * (?_ * ?_) + ?_ * ?_) * _ <;> omega
    _ = _ := by ring

/-- **All the tables** cost `O(p k N ν)` gates. -/
theorem hasCirc_expand (c₀ : ℕ) : ∃ C, ∀ {ℓ n p : ℕ} (D : Design ℓ), D.IsStandard c₀ n p → 0 < p →
    HasCirc D.expand (C * p * (D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N)) := by
  obtain ⟨C, cell⟩ := hasCirc_cell c₀
  refine ⟨2 * C + 3, fun {ℓ n p} D std pos => ?_⟩
  have cells := HasCirc.pi (f := fun (pk : D.PublicKey) j => (D.layout j).cell (pk.1 j)) fun j =>
    (cell D std j).comp_proj (f := fun pk : D.PublicKey => pk.1 j) (by fun_prop)
  have sums : HasCirc (fun (x : D.PublicKey × (Fin D.lengths → D.Cells → F2)) (c : D.Cells) => x.1.2.1 c + ∑ j, x.2 j c) _ :=
    .pi_const fun c => .add (IsProj.hasCirc (s := 0) (by fun_prop)) (.sum _ fun j _ => IsProj.hasCirc (s := 0) (by fun_prop))
  have arrange : IsProj fun (x : D.PublicKey × (D.Cells → F2)) (i : Fin D.k) => (fun c => x.2 (i, c), x.1.2.2 i) := by fun_prop
  refine ((cells.share sums).share (arrange.hasCirc (s := 0))).mono ?_
  have total := std.sum_wordLengths_le pos
  have few : D.lengths ≤ ∑ j, (D.layout j).w := le_trans (by simp) <| sum_le_sum (f := fun _ => 1) fun j _ => std.w_pos j
  have ν_pos : 0 < bitsPerCell n p D.k D.protocol.N := Nat.two_pow_pos _
  rw [← mul_sum, Fintype.card_prod (Fin D.k), D.protocol.card_cell]
  simp only [len_F2, card_univ, Fintype.card_fin]
  generalize bitsPerCell n p D.k D.protocol.N = ν at ν_pos
  generalize ∑ j, (D.layout j).w = sum at total few
  calc _ = C * (D.k * D.protocol.N * ν) * sum + D.k * D.protocol.N * 1 * (D.lengths + 1) := by ring
    _ ≤ C * (D.k * D.protocol.N * ν) * (2 * p) + D.k * D.protocol.N * ν * (3 * p) := by
        gcongr _ * ?_ + _ * ?_ * ?_ <;> omega
    _ = _ := by ring

end UnconditionalEncryption
