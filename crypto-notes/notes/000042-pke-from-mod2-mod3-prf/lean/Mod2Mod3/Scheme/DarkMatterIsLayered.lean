import Foundations.Math.Growth
import Mod2Mod3.Scheme.Layered
import Shared.Cryptography.Spaces

/-! # The mod-2/mod-3 function is layered

One layer multiplies bits of the key by bits of the input. Parities are free, so a second layer can read each bit of the
product kx as a residue modulo 3. A tree of gates with about n^(1/12) arguments then adds the residues in 25 layers. -/

namespace Mod2Mod3
open Pke Filter Finset Function
open Cryptography (Str)

/-- Residues are written in binary, as they are in the statements. -/
local instance bitsOfResidue : Bits F3 := ⟨Complexity.Idx F3, Complexity.bit⟩

local instance faithful_residue : Faithful F3 := ⟨Complexity.Faithful.inj (α := F3)⟩

private theorem len_residue : len F3 = 2 := (Nat.card_fin (Nat.clog 2 3)).trans (by norm_num)

/-- A tree of depth e, each of whose nodes adds w residues. -/
private theorem inW_sum {α : Type} [Bits α] {r B K w : ℕ} (w_pos : 0 < w) (fanIn : w * 2 ≤ K) (two : 2 ≤ B) (e : ℕ)
    {ι : Type} [Fintype ι] {y : ι → α → F3} (few : Fintype.card ι ≤ w ^ e) (h : ∀ i, InW (y i) r B K) :
    InW (fun x => ∑ i, y i x) (r + e) (w ^ e * B) K := by
  induction e generalizing ι with
  | zero =>
    rw [pow_zero, one_mul]
    have := Fintype.card_le_one_iff_subsingleton.1 few
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · exact (IsProj.const (0 : F3)).isAffine.inW.congr fun _ => Fintype.sum_empty _
    · exact (h i).congr fun _ => Fintype.sum_subsingleton _ i
  | succ e ih =>
    obtain ⟨leaf⟩ : Nonempty (ι ↪ Fin w × Fin (w ^ e)) :=
      Embedding.nonempty_of_card_le (by simpa [pow_succ'] using few)
    have subtree (j : Fin w) : InW (fun x => ∑ i : {i // (leaf i).1 = j}, y i x) (r + e) (w ^ e * B) K := by
      refine ih (le_trans ?_ (Fintype.card_fin _).le) fun i => h i
      exact Fintype.card_le_of_injective (fun i => (leaf i).2) fun i i' same =>
        Subtype.ext (leaf.injective (Prod.ext (i.2.trans i'.2.symm) same))
    have subtrees := InW.pi (f := fun x j => ∑ i : {i // (leaf i).1 = j}, y i x) subtree
    rw [Fintype.card_fin, ← mul_assoc, ← pow_succ'] at subtrees
    exact (subtrees.gate (fun s => ∑ j, s j) (by simpa [len_residue] using fanIn)
      (len_residue.trans_le (two.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos w_pos))))).congr
        fun x => (Fintype.sum_fiberwise (fun i => (leaf i).1) (y · x)).symm

private theorem inW_darkMatter {m n w e K : ℕ} (n_pos : 0 < n) (w_pos : 0 < w) (fanIn : w * 2 ≤ K) (rows : m ≤ w ^ e) :
    InW (uncurry fun k : Fin m × Fin n → F2 => darkMatter m n (.of (curry k))) (2 + e) (w ^ e * (n * 2)) K := by
  have product (i : Fin m) (j : Fin n) : InW (fun kx : (Fin m × Fin n → F2) × Str n => kx.1 (i, j) * kx.2 j) 1 2 K :=
    InW.mul (r := 0) (n := 1) (n' := 1) (IsProj.isAffine (by fun_prop)).inW (IsProj.isAffine (by fun_prop)).inW
      (by omega) (by omega)
  have parity : IsAffine fun y : Str n => ∑ j, y j := .sum _ fun j => (IsProj.apply j).isAffine
  have residue (i : Fin m) :
      InW (fun kx : (Fin m × Fin n → F2) × Str n => if ∑ j, kx.1 (i, j) * kx.2 j ≠ 0 then (1 : F3) else 0) 2 (n * 2) K := by
    have row := parity.comp_inW (InW.pi (f := fun (kx : (Fin m × Fin n → F2) × Str n) j => kx.1 (i, j) * kx.2 j) (product i))
    rw [Fintype.card_fin] at row
    exact row.gate (fun b => if b ≠ 0 then (1 : F3) else 0) (len_F2.trans_le (by omega)) (len_residue.trans_le (by omega))
  exact (inW_sum w_pos fanIn (by omega) e (by simpa using rows) residue).congr fun _ => (sum_boole _ _).symm

/-- With at most n² rows, both bits of the value are layered functions of the key and the input. -/
theorem layered_darkMatter : ∃ r c, ∀ᶠ n : ℕ in atTop, ∀ m ≤ n ^ 2, m * n ≤ n ^ c ∧ ∀ j : Complexity.Idx F3,
    InClass (uncurry fun (k : Fin m × Fin n → F2) x => Complexity.bit j (darkMatter m n (.of (curry k)) x)) r c n := by
  refine ⟨27, 4, ?_⟩
  have exponent : (0 : ℝ) < 1 / 12 := by norm_num
  have upper := (upExp_floor_rpow exponent.le).div_const 2
  have lower := (lowExp_floor_rpow exponent.le).div_const exponent two_pos
  filter_upwards [eventually_gt_atTop 0, lower.eventually_pos, (UpExp.id.pow 2).eventually_le (lower.pow 25) (by norm_num),
    ((upper.pow 25).mul (UpExp.id.mul (.const 2))).eventually_le (LowExp.id.pow 4) (by norm_num)]
    with n n_pos w_pos leaves width m rows
  refine ⟨(Nat.mul_le_mul_right n rows).trans (Nat.pow_le_pow_right (i := 3) n_pos (by omega)), fun j => ?_⟩
  exact (IsProj.id.bit (β := F3) j).isAffine.comp_inW <|
    (inW_darkMatter n_pos w_pos (Nat.div_mul_le_self ..) (rows.trans leaves)).mono le_rfl width (Nat.floor_le_ceil _)

end Mod2Mod3
