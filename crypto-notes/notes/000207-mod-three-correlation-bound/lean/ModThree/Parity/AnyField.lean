import ModThree.Statements
import ModThree.Parity.Differential
import ModThree.Background.Middle

/-!
# Parity in any characteristic other than 2 (Theorem 6.1)

As in `Differential.lean`, `δ` is the paper's `∂`, and `N` is its leading part.
-/

noncomputable section

namespace ModThree

open Finset Matrix Module Algebra

variable {K : Type} [Field K] {ℓ D : ℕ}

/-! ## Step 1: one block of `B = 2ℓ + 1` bits -/

namespace ParityBlock

/-- `(false, S)` stands for `u_S` and `(true, S)` for `v_S`. -/
abbrev Index (ℓ : ℕ) := Bool × {S : Finset (Fin (2 * ℓ + 1)) // #S ≤ ℓ}

/-- `u_S = (1 - f) y^S` and `v_S = f y^S`, where `f` is parity. -/
def vector (a : Index ℓ) (x : Fin (2 * ℓ + 1) → Bool) : K := if parity x = a.1 then signMonomial a.2.1 x else 0

/-- `u_S` has degree `|S|`, and `v_S` has degree `min (|S| + D, B - |S| - D)`. -/
def deg (D : ℕ) : Index ℓ → ℤ
  | (false, S) => #S.1
  | (true, S) => min (#S.1 + D) (2 * ℓ + 1 - #S.1 - D)

/-- `δ u_S = v_S` and `δ v_S = 0`. -/
def δ : Matrix (Index ℓ) (Index ℓ) K := of fun a b => if a.1 = true ∧ b.1 = false ∧ a.2 = b.2 then 1 else 0

theorem δ_mul (A : Matrix (Index ℓ) (Index ℓ) K) (a b : Index ℓ) :
    (δ * A : Matrix _ _ K) a b = if a.1 then A (false, a.2) b else 0 := by
  obtain ⟨_ | _, S⟩ := a <;> simp [Matrix.mul_apply, δ, Fintype.sum_prod_type]

theorem mul_δ (A : Matrix (Index ℓ) (Index ℓ) K) (a b : Index ℓ) :
    (A * δ : Matrix _ _ K) a b = if b.1 then 0 else A a (true, b.2) := by
  obtain ⟨_ | _, S⟩ := b <;> simp [Matrix.mul_apply, δ, Fintype.sum_prod_type]

theorem card_index : Fintype.card (Index ℓ) = 2 ^ (2 * ℓ + 1) := by
  simp only [Fintype.card_prod, Fintype.card_subtype, ← Nat.lt_add_one_iff, card_filter_card_lt, Fintype.card_fin,
    Nat.sum_range_choose_halfway]
  simp [pow_succ', pow_mul]

theorem exists_basis (two : (2 : K) ≠ 0) : ∃ b : Basis (Index ℓ) K ((Fin (2 * ℓ + 1) → Bool) → K), ∀ a, b a = vector a := by
  let U := Submodule.span K (Set.range (vector (K := K) (ℓ := ℓ)))
  have mem (a : Index ℓ) : vector a ∈ U := Submodule.subset_span ⟨a, rfl⟩
  have spans : U = ⊤ := eq_top_of_signMonomial_mem two fun S => by
    by_cases small : #S ≤ ℓ
    · rw [show signMonomial S = vector (false, ⟨S, small⟩) + vector (K := K) (true, ⟨S, small⟩) from
        funext fun x => by cases h : parity x <;> simp [vector, h]]
      exact add_mem (mem _) (mem _)
    · have small : #Sᶜ ≤ ℓ := by rw [card_compl, Fintype.card_fin]; omega
      rw [show signMonomial S = vector (false, ⟨Sᶜ, small⟩) - vector (K := K) (true, ⟨Sᶜ, small⟩) from
        funext fun x => by rw [signMonomial_eq_compl]; cases h : parity x <;> simp [vector, h]]
      exact sub_mem (mem _) (mem _)
  exact ⟨basisOfTopLeSpanOfCardEqFinrank vector spans.ge (card_index.trans (by simp)), by simp⟩

/-- Multiplication by `yᵢ` sends `u_S` to `u_T` and `v_S` to `ε v_T`. The sizes of `S` and `T` differ by at most one, and
`ε = 1` unless both are `ℓ`. -/
theorem variable_mul (i : Fin (2 * ℓ + 1)) (S : {S : Finset (Fin (2 * ℓ + 1)) // #S ≤ ℓ}) : ∃ T, ∃ ε : K,
    (∀ c, (fun x => sign (x i)) * vector (c, S) = (if c then ε else 1) • vector (K := K) (c, T)) ∧
    #T.1 ≤ #S.1 + 1 ∧ #S.1 ≤ #T.1 + 1 ∧ (ε = 1 ∨ #S.1 = ℓ ∧ #T.1 = ℓ) := by
  obtain ⟨S, small⟩ := S
  obtain ⟨T, toggle, near⟩ :
      ∃ T, (∀ x, sign (x i) * signMonomial S x = (signMonomial T x : K)) ∧ #T ≤ #S + 1 ∧ #S ≤ #T + 1 := by
    by_cases mem : i ∈ S
    · exact ⟨S.erase i, fun x => by simp [signMonomial, ← mul_prod_erase S _ mem, ← mul_assoc], by grind⟩
    · exact ⟨insert i S, fun x => by simp [signMonomial, mem], by grind⟩
  by_cases fits : #T ≤ ℓ
  · exact ⟨⟨T, fits⟩, 1, fun c => funext fun x => by simp [vector, toggle], near.1, near.2, .inl rfl⟩
  · have card : #Tᶜ = ℓ := by rw [card_compl, Fintype.card_fin]; omega
    refine ⟨⟨Tᶜ, card.le⟩, -1, fun c => funext fun x => ?_, by dsimp; omega, by dsimp; omega, .inr (by dsimp; omega)⟩
    cases c <;> cases h : parity x <;> simp [vector, toggle, h, signMonomial_eq_compl T]

theorem tame {b : Basis (Index ℓ) K ((Fin (2 * ℓ + 1) → Bool) → K)} (hb : ∀ a, b a = vector a) (i : Fin (2 * ℓ + 1)) :
    Tame (deg D) δ D (leftMulMatrix b fun x => sign (x i)) 1 := by
  choose T ε image up down exception using variable_mul (K := K) i
  have entry (a c S) :
      leftMulMatrix b (fun x => sign (x i)) a (c, S) = if (c, T S) = a then (if c then ε S else 1) else 0 := by
    rw [leftMulMatrix_eq_repr_mul, hb, image, ← hb, map_smul, Finsupp.smul_apply, b.repr_self_apply, smul_eq_mul, mul_boole]
  constructor
  · rintro a ⟨c, S⟩ lt
    rw [entry, ite_eq_right]
    rintro rfl
    have := up S
    have := down S
    cases c <;> simp only [deg] at lt <;> omega
  · rintro ⟨c', S'⟩ ⟨c, S⟩ lt
    rw [Matrix.sub_apply, δ_mul, mul_δ]
    by_cases moved : T S = S'
    · subst moved
      have := exception S
      cases c <;> cases c' <;> simp [entry]
      simp only [deg] at lt
      rw [this.resolve_right (by omega), sub_self]
    · simp [entry, moved]

/-- `N` pairs `u_S` with `v_S` whenever `|S| ≤ ℓ - D`. -/
theorem le_rank (le : D ≤ ℓ) :
    ∑ w ∈ range (ℓ - D + 1), (2 * ℓ + 1).choose w ≤ (leadingPart (deg (ℓ := ℓ) D) (δ (K := K)) D).rank := by
  let paired (c : Bool) (S : {S : Finset (Fin (2 * ℓ + 1)) // #S < ℓ - D + 1}) : Index ℓ := (c, ⟨S, by omega⟩)
  have identity : (leadingPart (deg D) (δ (K := K)) D).submatrix (paired true) (paired false) = 1 := by
    ext S T
    by_cases same : S = T
    · subst same
      rw [one_apply_eq]
      exact (ite_eq_left (by have := S.2; simp only [paired, deg]; omega)).trans (by simp [δ, paired])
    · simp [leadingPart, δ, paired, same, ← Subtype.ext_iff]
  refine le_trans ?_ (rank_submatrix_le _ (paired true) (paired false))
  rw [identity, Matrix.rank_one, Fintype.card_subtype, card_filter_card_lt, Fintype.card_fin]

end ParityBlock

/-- **Step 1.** On a block of at least `16D² - 1` bits, at most half of the basis is unpaired. -/
theorem differential_on_block (two : (2 : K) ≠ 0) (large : 8 * D ^ 2 ≤ ℓ + 1) :
    ∃ F : Differential (Fin (2 * ℓ + 1)) (ParityBlock.Index ℓ) K D, 2 * unpaired F.N ≤ Fintype.card (ParityBlock.Index ℓ) := by
  obtain ⟨b, hb⟩ := ParityBlock.exists_basis (ℓ := ℓ) two
  let F : Differential (Fin (2 * ℓ + 1)) (ParityBlock.Index ℓ) K D :=
    { basis := b, deg := ParityBlock.deg D, δ := ParityBlock.δ, χ := diagonal fun a => sign a.1
      parity_eq := by
        ext a a'
        have : (fun x => sign (parity x)) * b a' = (sign a'.1 : K) • b a' :=
          funext fun x => by by_cases h : parity x = a'.1 <;> simp [hb, ParityBlock.vector, h]
        by_cases h : a = a' <;> simp [leftMulMatrix_eq_repr_mul, this, h]
      keeps_degrees := leadingPart_diagonal _
      raises := fun ⟨c, S⟩ ⟨c', S'⟩ lt => ite_eq_right <| by
        rintro ⟨rfl : c = _, rfl : c' = _, rfl : S = _⟩
        simp only [ParityBlock.deg] at lt
        omega
      square := by ext; rw [ParityBlock.δ_mul]; simp [ParityBlock.δ]
      anticommutes := by ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> simp [ParityBlock.δ]; split_ifs <;> simp
      tame := ParityBlock.tame hb }
  refine ⟨F, ?_⟩
  have le : D ≤ ℓ := by have := Nat.le_self_pow two_ne_zero D; omega
  have thin : D * middle ℓ ≤ 1 / 4 := mul_middle_le (by norm_num) <| by
    have : (8 * D ^ 2 : ℝ) ≤ ℓ + 1 := by exact_mod_cast large
    linarith [sq_nonneg (D : ℝ)]
  have pairs : (1 / 2 - 1 / 4) * 2 ^ (2 * ℓ + 1) ≤ (F.N.rank : ℝ) :=
    le_trans (by gcongr) ((le_sum_choose le).trans (Nat.cast_le.2 (ParityBlock.le_rank le)))
  have : 2 ^ (2 * ℓ + 1) ≤ 4 * F.N.rank := by exact_mod_cast (by linarith : (2 ^ (2 * ℓ + 1) : ℝ) ≤ 4 * F.N.rank)
  rw [← ParityBlock.card_index] at this
  rw [unpaired]
  omega

/-! ## All blocks -/

/-- **Steps 2 and 4.** On `k` such blocks, at most a fraction `2⁻ᵏ` is unpaired. -/
theorem differential_on_blocks (two : (2 : K) ≠ 0) (large : 8 * D ^ 2 ≤ ℓ + 1) (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (F : Differential (Σ _ : Fin k, Fin (2 * ℓ + 1)) I K D),
      2 ^ k * unpaired F.N ≤ Fintype.card I := by
  induction k with
  | zero => exact ⟨_, inferInstance, inferInstance, .empty (finBasis _ _), (one_mul _).trans_le (Nat.sub_le _ _)⟩
  | succ k ih =>
    obtain ⟨I, _, _, rest, few⟩ := ih
    obtain ⟨first, half⟩ := differential_on_block two large
    refine ⟨_, inferInstance, inferInstance, first.cons (β := fun _ => Fin (2 * ℓ + 1)) rest, ?_⟩
    calc _ ≤ 2 ^ (k + 1) * (unpaired first.N * unpaired rest.N) :=
          Nat.mul_le_mul_left _ (first.unpaired_cons (β := fun _ => Fin (2 * ℓ + 1)) rest)
      _ = 2 * unpaired first.N * (2 ^ k * unpaired rest.N) := by ring
      _ ≤ _ := (Nat.mul_le_mul half few).trans (Fintype.card_prod _ _).ge

/-- **Theorem 6.1.** -/
theorem equalling_parity : EquallingParity := fun K _ _ n d P two hP => by
  have room := Nat.div_mul_le_self n (16 * (d + 1) ^ 2)
  generalize n / (16 * (d + 1) ^ 2) = k at *
  obtain ⟨ℓ, size⟩ := Nat.exists_eq_add_one_of_ne_zero (by positivity : 8 * (d + 1) ^ 2 ≠ 0)
  obtain ⟨I, _, _, F, few⟩ := differential_on_blocks two size.le k
  refine dens_eq_parity_le (κ := Σ _ : Fin k, Fin (2 * ℓ + 1)) hP
    (by simpa using le_trans (Nat.mul_le_mul_left k (by omega)) room) fun Q hQ => ?_
  have pos : (0 : ℝ) < Fintype.card I := by exact_mod_cast (card_index F.basis).symm ▸ Fintype.card_pos
  have mistakes : F.N.rank ≤ (1 - dens {x | Q x = sign (parity x)} : ℝ) * Fintype.card I := by
    rw [dens_agree, sub_sub_cancel, ← card_index F.basis, div_mul_cancel₀ _ pos.ne']
    exact_mod_cast F.rank_le_mistakes two hQ d.lt_succ_self
  have few : unpaired F.N ≤ (1 / 2 : ℝ) ^ k * Fintype.card I := by
    rw [_root_.one_div_pow, one_div_mul_eq_div, le_div_iff₀' (by positivity)]
    exact_mod_cast few
  have total : (unpaired F.N + 2 * F.N.rank : ℝ) = Fintype.card I := by exact_mod_cast unpaired_add F.N_square
  exact le_of_mul_le_mul_right (by rw [pow_add]; linarith) pos

end ModThree
