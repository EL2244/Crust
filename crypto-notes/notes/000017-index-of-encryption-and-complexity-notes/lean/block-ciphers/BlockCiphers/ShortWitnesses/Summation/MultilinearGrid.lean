import BlockCiphers.ShortWitnesses.Summation.CellsSharingsAndGrids
import BlockCiphers.ShortWitnesses.Summation.FunctionSpacesOfGrid
import Foundations.Circuit.Indicators
import Foundations.Math.Sizes

/-! A grid is built from multilinear extensions in n+1 variables over a field with 2^ν elements, with points over
this field as the owners of cells. `exists_grid` provides it for any nonempty set of at most 2^((n+1)ν) owners,
counts its positions, and bounds the number and circuit size of its basic functions. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

namespace Cube

variable {ν m n : ℕ} {K : BinField ν}

open Classical in
/-- A function vanishing at X splits over the positions, on those words whose extension has the same value at c
as the extension of X. -/
theorem exists_split (X : Letter K (n + 1) → F2) (c : Fin (n + 1) → K) {Ξ : (Letter K (n + 1) → F2) → F2}
    (hΞ : Ξ ∈ pointFns K (n + 1) ^ 4) (hX : Ξ X = 0) : ∃ T : Pos K n → (Letter K (n + 1) → F2) → F2,
      (∀ θ, T θ ∈ viewFns K (n + 1)) ∧
      ∑ θ, T θ = (fun z => if ev (word z) c + ev (word X) c = 0 then 1 else 0) * Ξ ∧
      ∀ θ z, owner θ (restr (word z) θ + restr (word X) θ) ≠ c → T θ z = 0 := by
  -- the function, in terms of the difference between a word and X
  let Ξ' (w : (Fin (n + 1) → F2) → K) : F2 := Ξ (word.symm (w + word X))
  refine ⟨fun θ z => if θ.2.2 = θ.1.removeNth c then last θ.1 (walk (word z + word X) θ.2.1 c) *
    (Ξ' (cut (rank θ.2.1) (word z + word X)) + Ξ' (cut (rank θ.2.1 + 1) (word z + word X))) else 0, ?_, ?_, ?_⟩
  · rintro ⟨i, Q, r⟩
    have mem {t} (ht : t ≤ 2 ^ (n + 1)) :=
      walk_mul_mem hΞ ht (cut t (word X) + word X) (fun w => last i (w + walk (word X) Q c)) Q c
    by_cases hr : r = i.removeNth c
    · simpa only [hr, ite_true, Ξ', walk_add, cut_add, mul_add, add_assoc] using!
        Submodule.add_mem _ (mem (rank_lt Q).le) (mem (rank_lt Q))
    · simpa only [hr, ite_false] using! Submodule.zero_mem _
  · funext z
    rw [Finset.sum_apply, sum_pos (Ξ := Ξ') (by simpa [Ξ'] using hX), ev_add]
    simp [Ξ', add_assoc, LinearBits.add_self X]
  · rintro ⟨i, Q, r⟩ z ne
    refine ite_eq_right_iff.2 ?_
    rintro (rfl : r = i.removeNth c)
    refine mul_eq_zero_of_left (by_contra fun h => ne ?_) _
    simpa only [restr_add] using! owner_eq h

variable {D : Type} [Nonempty D]

open Classical in
/-- The grid in which the points e j are the owners. -/
noncomputable def grid (e : D ↪ (Fin (n + 1) → K)) : Grid D where
  Θ := Pos K n
  Lt := Letter K (n + 1)
  U := View K (n + 1) × ViewVal K (n + 1)
  Fs := .of (K × K)
  neLt := ⟨⟨0, K.exists_bit_one.choose⟩⟩
  restr z := restr (word z)
  basic := basic
  C := pointFns K (n + 1)
  zero X j z := if ev (word z) (e j) + ev (word X) (e j) = 0 then 1 else 0
  own X c := Function.invFun e (owner c.1 (c.2 + restr (word X) c.1))
  restr_affine := .of_additive fun z z' => by rw [map_add, restr_add]
  one_mem := comp_ev_mem 1 0
  coord_mem := coord_mem_pointFns
  zero_mem X j := comp_ev_mem (fun k => if k + ev (word X) (e j) = 0 then 1 else 0) (e j)
  zero_self X j := ite_eq_left (LinearBits.add_self _)
  pow_le := pow_le_viewFns
  split X j Ξ hΞ hX :=
    let ⟨T, mem, sum, supp⟩ := exists_split X (e j) hΞ hX
    ⟨T, mem, sum, fun θ z ne => supp θ z fun eq =>
      ne ((congrArg _ eq).trans (Function.leftInverse_invFun e.injective j))⟩

theorem card_letter : Fintype.card (Letter K m) = 2 ^ m * ν := by
  simp [card_idx, K.len_eq]

theorem hasCirc_basic : HasCirc (basic (K := K) (m := m))
    (Fintype.card (View K m × ViewVal K m) * (len (ViewVal K m) * (2 ^ m * ν + 2))) := by
  classical
  simpa only [len_fun, card_letter, len_F2, mul_one] using!
    hasCirc_indicators fun κ : View K m => IsAffine.of_additive κ.val_add

theorem card_viewVal_le (hm : 1 ≤ m) : Fintype.card (ViewVal K m) ≤ (2 ^ (m * ν)) ^ 6 := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, K.card, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by nlinarith)

theorem card_view_le (hν : 1 ≤ ν) (hm : 1 ≤ m) : Fintype.card (View K m) ≤ (2 ^ (m * ν)) ^ 8 := by
  have cube : 2 ^ m ≤ (2 ^ (m * ν)) ^ 1 := by simpa using Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right m hν)
  have points : Fintype.card (Fin m → K) = 2 ^ (m * ν) := by simp [K.card, ← pow_mul, mul_comm]
  have two : 2 ≤ 2 ^ (m * ν) := Nat.le_self_pow (by positivity) 2
  simp only [Fintype.card_prod, points, Fintype.card_fun (α := Fin 4), Fintype.card_fin]
  exact mul_le_pow_add (mul_le_pow_add (by simpa using cube) (pow_one _).ge)
    (mul_le_pow_add (add_le_pow_succ two cube (pow_zero _).ge) le_rfl)

end Cube

open Cube in
theorem exists_grid {n ν : ℕ} (hν : 1 ≤ ν) (D : Type) [Fintype D] [Nonempty D]
    (card : Fintype.card D ≤ 2 ^ ((n + 1) * ν)) : ∃ g : Grid D,
      Fintype.card g.Θ = (n + 1) * 2 ^ (n + 1) * 2 ^ (n * ν) ∧ len g.Fs = 2 * ν ∧
      Fintype.card g.Lt = 2 ^ (n + 1) * ν ∧ Fintype.card g.U ≤ 2 ^ (20 * ((n + 1) * ν)) ∧
      HasCirc g.basic (2 ^ (30 * ((n + 1) * ν))) := by
  obtain ⟨K⟩ := exists_binField hν
  obtain ⟨e⟩ : Nonempty (D ↪ (Fin (n + 1) → K)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [K.card, ← pow_mul, mul_comm] using card)
  set M := 2 ^ ((n + 1) * ν) with hM
  have two : 2 ≤ M := Nat.le_self_pow (by positivity) 2
  have vals : Fintype.card (ViewVal K (n + 1)) ≤ M ^ 6 := card_viewVal_le n.succ_pos
  have units : Fintype.card (View K (n + 1) × ViewVal K (n + 1)) ≤ M ^ 14 :=
    (Fintype.card_prod ..).trans_le (mul_le_pow_add (card_view_le hν n.succ_pos) vals)
  have letters : 2 ^ (n + 1) * ν ≤ M ^ 2 := sq M ▸ Nat.mul_le_mul
    (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ hν))
    ((Nat.le_mul_of_pos_left _ n.succ_pos).trans Nat.lt_two_pow_self.le)
  have bits : len (ViewVal K (n + 1)) ≤ M ^ 6 := Nat.lt_two_pow_self.le.trans (card_eq_two_pow_len.ge.trans vals)
  rw [mul_comm 20, mul_comm 30, pow_mul _ _ 20, pow_mul _ _ 30, ← hM]
  refine ⟨grid e, ?_, ?_, card_letter, units.trans (Nat.pow_le_pow_right (by omega) (by decide)),
    hasCirc_basic.mono ?_⟩
  · change Fintype.card (Pos K n) = _
    simp [K.card, ← pow_mul, mul_comm ν, mul_assoc]
  · change len (K × K) = _
    rw [len_prod, K.len_eq, two_mul]
  · exact (mul_le_pow_add units (mul_le_pow_add bits (add_le_pow_succ two letters (two.trans (pow_one M).ge)))).trans
      (Nat.pow_le_pow_right (by omega) (by decide))

end Pke.Kdm
