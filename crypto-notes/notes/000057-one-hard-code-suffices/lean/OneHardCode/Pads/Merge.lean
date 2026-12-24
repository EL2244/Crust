import OneHardCode.Pads.Shorten
import OneHardCode.Degree.Mergeable

/-!
# From a product to one codeword

Once the secret is short, every factor is a polynomial of the class `𝒮` (see `Degree/Mergeable`). The factors are multiplied
in a binary tree, and the degree is halved after each level. This needs copies of the whole product, and leaves a remainder
of low rank.

This is Lemma 11.5. All our factors have the same secret, so one string is masked for each level of the tree and not for each
node.
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Cryptography Fintype Matrix
open scoped Kronecker

/-- The product of the first `k` terms of a sequence. -/
abbrev product {R : Type} [Monoid R] (f : ℕ → R) (k : ℕ) : R := word (fun _ => 1) f k

theorem product_one {R : Type} [Monoid R] (f : ℕ → R) : product f 1 = f 0 := (mul_one _).trans (one_mul _)

theorem word_eq_product {R : Type} [Monoid R] (X : ℕ → R) (z : R) {k l : ℕ} (lt : k < l) :
    word X (fun _ => z) k = product (fun j => if j < k then X j * z else if j = k then X k else 1) l := by
  have start (i) (le : i ≤ k) :
      word X (fun _ => z) i = product (fun j => if j < k then X j * z else if j = k then X k else 1) i * X i := by
    induction i with
    | zero => simp [word]
    | succ i ih => simp [word, ih (by omega), show i < k from le, mul_assoc]
  induction l, lt using Nat.le_induction with
  | base => simp [start k le_rfl, word]
  | succ l le ih => simpa [word, show ¬l < k by omega, show l ≠ k by omega] using ih

variable {I M m n w : Type} [Fintype M] [Fintype m] [Fintype n] [Fintype w] [DecidableEq w] {𝒮 : Set (M → F2)}
  {U : I → Matrix m n F2} {κ x r r₀ σ g h W ρ v N : ℕ} {ε ε' : ℝ}

theorem product_pairs (f : ℕ → Matrix w w F2) (k t : ℕ) :
    product f (k * 2) ⊗ₖ (1 : Square t) = product (fun j => (f (j * 2) * f (j * 2 + 1)) ⊗ₖ (1 : Square t)) k := by
  induction k with
  | zero => exact one_kronecker_one
  | succ k ih =>
    rw [Nat.succ_mul]
    simp only [product, word, Matrix.mul_one] at ih ⊢
    rw [← ih, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- Each `U i` can be hidden, up to rank `r`, as a product of `2 ^ h` matrices on `w` that belong to the class `𝒮`. -/
def InFactors (𝒮 : Set (M → F2)) (U : I → Matrix m n F2) (w : Type) [Fintype w] [DecidableEq w] (h r : ℕ) (ε : ℝ) : Prop :=
  ∃ (L : Matrix m w F2) (R : Matrix w n F2), Hides ε fun i (A : ℕ → M → Matrix w w F2) =>
    ∃ ψ : 𝒮, (U i + L * product (fun j => codeword (A j) ψ.1) (2 ^ h) * R).rank ≤ r

omit [Fintype m] in
/-- Factors that are affine in a short secret belong to the class. -/
theorem Writes.inFactors {S : Space} {Z : S → Matrix w w F2} {k : ℕ} (H : Writes U Z k r ε) (affine : Affine Z)
    (mergeable : Mergeable 𝒮 r₀ σ g ε') (short : dim S < r₀) (few : k < 2 ^ h) : InFactors 𝒮 U w h r ε := by
  obtain ⟨L, R, H⟩ := H
  -- With a constant bit in the secret, `Z` is linear.
  obtain ⟨Z', homogeneous⟩ : ∃ Z' : F2 × S →+ Matrix w w F2, ∀ y, Z' (1, y) = Z y := by
    obtain ⟨ℓ, c, affine⟩ := affine
    refine ⟨.mk' (fun y => ℓ y.2 + y.1 • c) fun _ _ => ?_, fun y => (congrArg _ (one_smul F2 c)).trans (affine y).symm⟩
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    abel
  obtain ⟨strings, all⟩ := mergeable.linear
  have fits : dim (F2 × S) ≤ r₀ := by rw [dim_prod, dim_F2]; omega
  obtain ⟨list, spans⟩ : ∃ list : M → F2 × S, ∀ y, ∃ ψ : 𝒮, codeword list ψ.1 = y := by
    let φ (y : Str r₀) := (coords (F2 × S)).symm fun i => y (i.castLE fits)
    refine ⟨fun u => φ (strings u), fun y => ?_⟩
    obtain ⟨ψ, mem, eq⟩ := all fun j => if h : j.1 < dim (F2 × S) then coords _ y ⟨j, h⟩ else 0
    refine ⟨⟨ψ, mem⟩, ?_⟩
    rw [codeword_comp φ fun _ _ => (coords (F2 × S)).symm.map_add _ _, ← eq]
    exact (LinearEquiv.symm_apply_eq _).2 (funext fun i => dite_eq_left i.2)
  let factor (X : ℕ → Matrix w w F2) (j : ℕ) (y : F2 × S) : Matrix w w F2 :=
    if j < k then X j * Z' y else y.1 • if j = k then X k else 1
  refine ⟨L, R, H.map id (fun X j u => factor X j (list u)) (fun i X ⟨y, H⟩ => ?_) (by simp only [factor]; affine)⟩
  obtain ⟨ψ, eq⟩ := spans (1, y)
  have linear (j) := codeword_comp (factor X j) (fun _ _ => by
    simp only [factor, Prod.fst_add, map_add, add_smul, Matrix.mul_add]; split_ifs <;> rfl) list ψ.1
  refine ⟨ψ, ?_⟩
  simp only [linear, eq]
  simpa only [factor, one_smul, homogeneous, ← word_eq_product X _ few, id] using H

/-- One level of the tree. -/
theorem InFactors.halve (H : InFactors 𝒮 U w (h + 1) r (loss κ x)) (mergeable : Mergeable 𝒮 r₀ σ g (loss κ σ))
    (few : card M ≤ 2 ^ N) (narrow : card w ≤ 2 ^ N) (low : card w ≤ 2 ^ (ρ + g)) (hσ : σ ≤ N) (hh : h ≤ N) :
    InFactors 𝒮 (fun i => U i ⊗ₖ (1 : Square σ)) (w × Fin (2 ^ σ)) h (r * 2 ^ σ + 2 ^ h * 2 ^ (ρ + σ))
      (loss κ (x + (11 * N + 3))) := by
  obtain ⟨L, R, H⟩ := H
  let Pub := (ℕ → M → Matrix w w F2) × (M × M → M → Square σ)
  have pairs (j : ℕ) := (Ands.affine fun p : Pub => p.1 (j * 2)).map₂ (.affine fun p : Pub => p.1 (j * 2 + 1))
    fun A B (i : M × M) => A i.1 * B i.2
  have lists := ands_initial (2 ^ h) fun j => (pairs j).map₂ (.affine fun p : Pub => p.2) fun Γ F u => ∑ i, Γ i ⊗ₖ F i u
  refine ⟨L ⊗ₖ (1 : Square σ), R ⊗ₖ (1 : Square σ),
    ((H.seq_loss (mergeable.merge.comap (fun ψ => (ψ, ψ)) fun _ _ => id)).map_loss lists (N * 10 + 1) ?_ ?_).lose (by omega)⟩
  · have one := Nat.two_pow_pos N
    have := two_pow_le hσ
    have := two_pow_le hh
    simp only [dim_fun, dim_matrix, card_prod, card_fin, Nat.add_zero, pow_succ 2 (N * 10), pow_mul]
    generalize 2 ^ N = D at *
    calc _ ≤ D * (D * D * (D * D) * (D * D * (D * (D * D))) + D * (D * D) * (D * (D * D))) := by gcongr
      _ ≤ _ := by linarith [Nat.pow_le_pow_right one (show 7 ≤ 10 by omega)]
  rintro i ⟨A, F⟩ ⟨ψ, old, ψ', mem, close⟩
  have old := (rank_copies_le _ σ).trans (Nat.mul_le_mul_right _ old)
  have copies (Y : Matrix w w F2) :
      (L * Y * R) ⊗ₖ (1 : Square σ) = L ⊗ₖ (1 : Square σ) * Y ⊗ₖ (1 : Square σ) * R ⊗ₖ (1 : Square σ) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one]
  rw [add_kronecker, copies, Nat.pow_succ, product_pairs] at old
  refine ⟨⟨ψ', mem⟩, rank_triangle old (rank_sandwich (rank_word_le _ fun j lt => ?_) _ _)⟩
  have swap (Γ : M × M → Matrix w w F2) : codeword (fun u => ∑ i, Γ i ⊗ₖ F i u) ψ' = ∑ i, Γ i ⊗ₖ codeword (F i) ψ' := by
    rw [Finset.sum_congr rfl fun i _ => (codeword_comp (Γ i ⊗ₖ ·) (kronecker_add _) (F i) ψ').symm]
    simp only [codeword_def, Finset.smul_sum]
    exact Finset.sum_comm
  dsimp only
  rw [ite_eq_left lt, codeword_mul, swap]
  refine (Nat.cast_le (α := ℝ)).1 ((close w _).trans ?_)
  have low : (card w : ℝ) ≤ 2 ^ (ρ + g) := by exact_mod_cast low
  calc _ ≤ 1 / 2 ^ g * 2 ^ (ρ + g) * (card (Fin (2 ^ σ)) : ℝ) := by gcongr
    _ = _ := by simp only [card_fin, pow_add]; push_cast; field_simp

/-- The whole tree (Lemma 11.5). -/
theorem InFactors.spanned (H : InFactors 𝒮 U w h r (loss κ x)) (mergeable : Mergeable 𝒮 r₀ σ g (loss κ σ)) (few : card M ≤ 2 ^ σ)
    (narrow : card w ≤ 2 ^ W) (low : W ≤ ρ + g) (copies : h * σ ≤ v) (hW : W + v ≤ N) (hσ : σ ≤ N) (hh : h ≤ N) :
    Spanned (fun i => U i ⊗ₖ (1 : Square v)) σ ((r + 2 ^ (h + ρ)) * 2 ^ v) (loss κ (x + h * (11 * N + 3))) := by
  induction h generalizing m n w W ρ r v x with
  | zero =>
    obtain ⟨L, R, H⟩ := H
    have single : Spanned U σ r (loss κ x) := ⟨M, _, few, H.map id (fun A u => L * A 0 u * R) fun i A ⟨ψ, H⟩ => ⟨ψ.1, by
      rw [codeword_comp (fun Y : Matrix w w F2 => L * Y * R) (by simp [Matrix.mul_add, Matrix.add_mul])]
      rwa [Nat.pow_zero, product_one] at H⟩⟩
    exact (single.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _)).copies v
  | succ h ih =>
    rw [Nat.succ_mul] at copies ⊢
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show σ ≤ v by omega)
    have next := H.halve (ρ := ρ) mergeable (few.trans (two_pow_le hσ)) (narrow.trans (two_pow_le (by omega)))
      (narrow.trans (two_pow_le low)) hσ (by omega)
    exact ((ih (W := W + σ) (ρ := ρ + σ) (v := v) next (by simpa using mul_le_two_pow narrow (le_refl (2 ^ σ)))
      (by omega) (by omega) (by omega) (by omega)).join_copies le_rfl).mono le_rfl (le_of_eq (by ring)) (by omega)

/-- Secrets of length `2 ^ s` lie in a class that has `2 ^ σ` coefficients, and is closed under products on `2 ^ σ` copies, up to
relative rank `2 ^ (-g)`. -/
def CanMerge (κ s σ g : ℕ) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (𝒮 : Set (M → F2)), card M ≤ 2 ^ σ ∧ Mergeable 𝒮 (2 ^ (s + 1)) σ g (loss κ σ)

/-- What the construction takes from the given code, for matrices on at most `N` index bits. -/
structure Tools where
  /-- The bits of security. -/
  κ : ℕ
  /-- The bound on all numbers of index bits. -/
  N : ℕ
  /-- Secrets are shortened to the length `2 ^ s₀`, in `steps` steps of degree `j`. -/
  (s₀ steps j : ℕ)
  /-- Halving the degree leaves relative rank `2 ^ (-g)`, and takes `2 ^ σ` copies and coefficients. -/
  (g σ : ℕ)
  pos : 0 < j
  shortens : ∀ s ≤ N, s₀ ≤ s → ShortensTo κ j s₀ steps s
  merges : CanMerge κ s₀ σ g

/-- **Copies of a factorization are one codeword, up to low rank.** The width grows by `E` bits, and the tree has `d` levels. -/
theorem Factored.spanned (T : Tools) {a s ω f : ℕ} (H : Factored U W a s h r (loss T.κ x)) (selects : Selects s ω f) (E d ρ v : ℕ)
    (room : max a (ω + f) + T.j * ω ≤ W) (wider : T.steps * (T.j * (f + 1)) ≤ E) (levels : h + T.steps * T.j < d)
    (copies : d * T.σ ≤ v) (low : W + E ≤ ρ + T.g) (bounds : T.s₀ ≤ s ∧ s ≤ T.N ∧ W + E + v ≤ T.N ∧ d + 5 ≤ T.N) :
    Spanned (fun i => U i ⊗ₖ (1 : Square v)) T.σ ((r + 2 ^ (d + ρ)) * 2 ^ v) (loss T.κ (x + d * (21 * T.N))) := by
  obtain ⟨M, _, 𝒮, few, mergeable⟩ := T.merges
  obtain ⟨b, t, k, S, Γ, -, narrow, short, length, affine, H⟩ :=
    H.shorten (N := T.N) (T.shortens s bounds.2.1 bounds.1) selects T.pos room (by omega) (by omega)
  have := Nat.le_mul_of_pos_left T.σ (show 0 < d by omega)
  have factors := H.inFactors (h := d) (affine.additive (· ⊗ₖ (1 : Square t)) fun _ _ => add_kronecker _ _ _) mergeable
    (short.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))) (length.trans_lt (Nat.pow_lt_pow_right one_lt_two levels))
  refine (factors.spanned (N := T.N) mergeable few (by simpa [pow_add] using two_pow_le (show b + t ≤ W + E by omega)) low copies
    (by omega) (by omega) (by omega)).mono le_rfl le_rfl ?_
  have := Nat.le_mul_of_pos_right T.steps T.pos
  linarith [Nat.mul_le_mul_right T.N (show T.steps ≤ d by omega), Nat.mul_le_mul_left d (show 3 ≤ T.N by omega)]

end OneHardCode.Pads
