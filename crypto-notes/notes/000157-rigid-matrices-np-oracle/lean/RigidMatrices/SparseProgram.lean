import RigidMatrices.SparseProgram.Overlay
import RigidMatrices.SparseProgram.SetSystem
import Shared.LinearAlgebra.GrowthTactic

/-!
# Many sparse matrices from a few

Any list of sparse families of matrices is computed from `O(log N)` sparse families and from products of very thin
factors, by a shallow linear program with a constant number of instructions for each family. This is the paper's lemma
"A program for known families". We only need the program to exist, since the oracle finds it and the verifier checks it.

1. `SetSystem`, `Agreement`: after the thin products are subtracted, the row and the column of each nonzero entry agree
   in `16 t` of their `896 t` digits in base 64, where chance would give `14 t`.
2. `ErasureCode`, `Overlay`: as long as `15 t` digits agree, any `29 D` families are computed from `28 D`, for some
   `D = O(t)`. One agreeing digit is lost.
3. `Iteration`: this is repeated until `O(t)` families are left.

The paper works in base 32, where 32 families become 31.5. Base 64 leaves more room in the estimates.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Filter Finset Matrix

variable (K : Type) [Field K] [Fintype K]

/-- Step 1: sparse matrices of order `2 ^ ν` differ from matrices of large agreement by very thin products. -/
theorem exists_agreeing {ν t : ℕ} (ht : t = ν / 5392) (large : 10 ^ 5 ≤ t) (logarithmic : 4 * ν ≤ 2 ^ t) {κ R : Type}
    [Fintype κ] [CommRing R] (G : κ → Square (2 ^ ν) R) (few : Fintype.card κ ≤ 2 ^ ν)
    (sparse : ∀ k, Sparse (2 ^ (ν / 8)) (G k)) :
    ∃ (L : Columns (Fin (2 ^ ν)) (112 * (8 * t)) (ZMod 64)) (row : _) (Cell : Type) (_ : Fintype Cell),
      Fintype.card Cell ≤ 2 ^ (ν - ν / 500) ∧ ∀ k, ∃ (A : Matrix _ Cell R) (B : Matrix Cell _ R),
        RowSparse (2 ^ (ν / 8)) A ∧ RowSparse (2 ^ (692 * t)) B ∧ HasAgreement row L.label (16 * t) (G k - A * B) := by
  have digits : Fintype.card (ZMod 64) ^ (112 * (8 * t)) = 2 ^ (6 * (112 * (8 * t))) := by
    rw [ZMod.card, pow_mul 2 6]
    rfl
  obtain ⟨L⟩ := Columns.nonempty (n := Fin (2 ^ ν)) (Q := ZMod 64) (d := 112 * (8 * t)) <| by
    rw [digits, Fintype.card_fin]
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 692 * t := ⟨_, rfl⟩
  obtain ⟨I, far⟩ := exists_set_system (ZMod (2 ^ σ)) (8 * t) <|
    calc _ ≤ 2 ^ t * 2 ^ σ := Nat.mul_le_mul (by omega) (ZMod.card _).le
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  have : NeZero (4 * ν) := ⟨by omega⟩
  obtain ⟨row, agree⟩ := exists_agreement (load := 4 * ν) (j := 16 * t) L I G
    (fun a b ne => le_trans (by omega) (far a b ne)) sparse
    (by rw [ZMod.card]; exact Nat.pow_le_pow_right two_pos (by omega))
    (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, digits, ZMod.card, ← pow_add, ← pow_add, ← pow_succ']
      exact Nat.pow_le_pow_right two_pos (by omega))
    (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, digits, ZMod.card]
      refine (Nat.mul_le_mul_right (2 ^ 2) (Nat.mul_le_mul_right _ few)).trans_lt ?_
      rw [← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_lt_pow_right one_lt_two (by omega))
  rw [ZMod.card] at agree
  refine ⟨L, row, _, inferInstance, ?_, hσ ▸ agree⟩
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, digits]
  refine (Nat.mul_le_mul_left _ logarithmic).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- Step 2: any `29 D` families of large agreement are computed from `28 D`, which have `2 ^ e = O(t)` times as many
entries in a row. -/
theorem shrinks_stage : ∃ C : ℕ, ∀ {t e : ℕ}, 0 < t → 2 ^ 23 * t ≤ 2 ^ e →
    ∀ {Λ n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Algebra K R] (L : Columns n (112 * (8 * t)) (ZMod 64))
      (row : n → Fin (112 * (8 * t)) → ZMod 64) {j τ τ' : ℕ}, 15 * t ≤ j + 1 → 2 ^ e * τ ≤ τ' →
      Shrinks (V := Λ → Matrix n n R) rearrangements (rowSparse τ') (agreeing row L.label (j + 1) τ) (29 * (256000 * t))
        (agreeing row L.label j (2 ^ e * τ)) (28 * (256000 * t)) (C * 2 ^ e) (C * (e + 1) ^ 2) := by
  obtain ⟨C, code⟩ := exists_erasure_code K 8000
  refine ⟨64 * C + 2 ^ 13, fun {t e} pos power Λ n R _ _ _ _ L row j τ τ' agree allowed => ?_⟩
  obtain ⟨E, circuit, tolerates⟩ := code (116000 * t) (112 * (8 * t)) (15 * t) e (by omega) (by omega) (by omega)
  have batch := shrinks_batch (Λ := Λ) (R := R) (row := row) L circuit tolerates agree
    ((Nat.mul_le_mul_right τ (by omega)).trans allowed)
  rw [ZMod.card, ← mul_assoc 64 _ τ] at batch
  have deep : 0 < (e + 1) ^ 2 := by positivity
  refine (batch.inputs (A'' := agreeing row L.label j (2 ^ e * τ))
    fun G h => ⟨rowSparse_mono (Nat.mul_le_mul_right τ (by omega)) h.1, h.2⟩).mono (by omega) (by omega) ?_ ?_
  all_goals rw [add_mul, mul_assoc 64 C]; omega

/-- A stage works with a power of two `2 ^ e = Θ(t)`, and has depth `O(e²) = O(log² t)`. -/
theorem exists_power_near {t : ℕ} (pos : 0 < t) :
    ∃ e, 2 ^ 23 * t ≤ 2 ^ e ∧ 2 ^ e ≤ 2 ^ 24 * t ∧ (e + 1) ^ 2 ≤ (25 * (t.log2 + 1)) ^ 2 := by
  have := Nat.log2_self_le pos.ne'
  have := t.lt_log2_self
  have := Nat.pow_add 2 t.log2 24
  exact ⟨t.log2 + 24, by omega, by omega, Nat.pow_le_pow_left (by omega) 2⟩

/-- Step 3: any `W` families of large agreement are computed from `O(t)`. -/
theorem shrinks_agreeing : ∃ C : ℕ, ∀ t w : ℕ, 0 < t → C * (w * (t.log2 + 1) ^ 2) ≤ t →
    ∀ {Λ n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Algebra K R] (L : Columns n (112 * (8 * t)) (ZMod 64))
      (row : n → Fin (112 * (8 * t)) → ZMod 64) (τ W : ℕ), W < 2 ^ w →
      Shrinks (V := Λ → Matrix n n R) rearrangements (rowSparse (2 ^ t * τ))
        (agreeing row L.label (16 * t) τ) W (rowSparse (2 ^ t * τ)) (C * t) (C * (W + t * t)) t := by
  obtain ⟨C₀, stage⟩ := shrinks_stage K
  obtain ⟨C, hC⟩ : ∃ C, C = (C₀ + 1) * 2 ^ 24 := ⟨_, rfl⟩
  refine ⟨60 * C, fun t w pos short Λ n R _ _ _ _ L row τ W few => ?_⟩
  obtain ⟨e, lower, upper, square⟩ := exists_power_near pos
  -- There are `20 w` stages. Together they have depth at most `t`, and make rows at most `2 ^ t` times as dense.
  have shallow : 20 * w * e + 20 * w + 20 * w * (C₀ * (e + 1) ^ 2) ≤ t :=
    calc _ = 20 * w * (e + 1 + C₀ * (e + 1) ^ 2) := by ring
      _ ≤ 20 * w * ((25 * (t.log2 + 1)) ^ 2 + C₀ * (25 * (t.log2 + 1)) ^ 2) := Nat.mul_le_mul_left _ <|
        Nat.add_le_add ((Nat.le_self_pow two_ne_zero _).trans square) (Nat.mul_le_mul_left _ square)
      _ = 12500 * (C₀ + 1) * (w * (t.log2 + 1) ^ 2) := by ring
      _ ≤ t := le_trans (Nat.mul_le_mul_right _ (by omega)) short
  have dense {i : ℕ} (le : i ≤ 20 * w) : 2 ^ (i * e) * τ ≤ 2 ^ t * τ :=
    Nat.mul_le_mul_right τ (Nat.pow_le_pow_right two_pos (by have := Nat.mul_le_mul_right e le; omega))
  let A (i : ℕ) : Set (Λ → Matrix n n R) := agreeing row L.label (16 * t - i) (2 ^ (i * e) * τ)
  have stages (i) (lt : i < 20 * w) : Shrinks rearrangements (rowSparse (2 ^ t * τ)) (A i) (29 * (256000 * t))
      (A (i + 1)) (28 * (256000 * t)) (C * t) (C₀ * (e + 1) ^ 2) := by
    have next : 2 ^ e * (2 ^ (i * e) * τ) = 2 ^ ((i + 1) * e) * τ := by ring
    have one := stage (Λ := Λ) (R := R) pos lower L row (j := 16 * t - (i + 1)) (by omega) (next.trans_le (dense lt))
    rw [next, show 16 * t - (i + 1) + 1 = 16 * t - i by omega] at one
    exact one.mono le_rfl le_rfl (by rw [hC, mul_assoc]; exact Nat.mul_le_mul C₀.le_succ upper) le_rfl
  have all := (Shrinks.repeated stages pos (by omega) few).inputs fun G h => rowSparse_mono (dense le_rfl) h.1
  simp only [A, Nat.sub_zero, zero_mul, pow_zero, one_mul] at all
  refine all.mono le_rfl ?_ ?_ (by omega)
  · simp only [← mul_assoc]
    exact Nat.mul_le_mul_right t (by omega)
  · have := Nat.mul_le_mul_right t (show 20 * w ≤ t by omega)
    rw [mul_comm 60 C, mul_assoc C]
    exact Nat.mul_le_mul_left C (by omega)

/-- **The program.** Take `2 ^ O(√ν)` families `G w` of `N ^ (1/8)`-sparse matrices of order `N = 2 ^ ν`. After sparse
products `A w * B w` of width `N ^ 0.998` are subtracted, they are computed from `O(ν)` inputs, in depth at most `ν / 5000` and with
`O(1)` instructions for each. No row of an input or a result has more than `N ^ 0.26` nonzero entries. -/
theorem exists_program : ∃ C : ℕ, ∀ c : ℕ, ∀ᶠ ν : ℕ in atTop,
    ∀ {ι Λ R : Type} [Fintype ι] [Fintype Λ] [CommRing R] [Algebra K R] (G : ι → Λ → Square (2 ^ ν) R),
      Fintype.card ι ≤ 2 ^ (c * (ν.sqrt + 1)) → Fintype.card Λ ≤ 2 ^ (c * (ν.sqrt + 1)) →
      (∀ w ℓ, Sparse (2 ^ (ν / 8)) (G w ℓ)) →
      ∃ (Cell : Type) (_ : Fintype Cell) (A : ι → Λ → Matrix _ Cell R) (B : ι → Λ → Matrix Cell _ R)
        (inputs : Finset (Λ → Square (2 ^ ν) R)),
        Fintype.card Cell ≤ 2 ^ (ν - ν / 500) ∧
        (∀ w ℓ, RowSparse (2 ^ (ν / 8)) (A w ℓ) ∧ RowSparse (2 ^ (13 * ν / 100)) (B w ℓ)) ∧
        #inputs ≤ C * ν ∧ (∀ x ∈ inputs, x ∈ rowSparse (2 ^ (26 * ν / 100))) ∧
        Computes rearrangements (rowSparse (2 ^ (26 * ν / 100))) inputs
          (Set.range fun w ℓ => G w ℓ - A w ℓ * B w ℓ) (C * (Fintype.card ι + ν * ν)) (ν / 5000) := by
  obtain ⟨C, shrinks⟩ := shrinks_agreeing K
  refine ⟨C, fun c => ?_⟩
  have short : ∀ᶠ ν : ℕ in atTop, C * ((c * (ν.sqrt + 1) + 1) * ((ν / 5392).log2 + 1) ^ 2) ≤ ν / 5392 := by growth
  have logarithmic : ∀ᶠ ν : ℕ in atTop, 4 * ν ≤ 2 ^ (ν / 5392) := by growth
  have subpolynomial : ∀ᶠ ν : ℕ in atTop, c * (ν.sqrt + 1) + c * (ν.sqrt + 1) ≤ ν := by growth
  filter_upwards [short, logarithmic, subpolynomial, eventually_ge_atTop (10 ^ 9)]
    with ν short logarithmic subpolynomial large ι Λ R _ _ _ _ G fewι fewΛ sparse
  generalize ht : ν / 5392 = t at short logarithmic
  obtain ⟨L, row, Cell, _, thin, agree⟩ := exists_agreeing ht.symm (by omega) logarithmic (fun k : ι × Λ => G k.1 k.2)
    (by
      rw [Fintype.card_prod]
      exact (Nat.mul_le_mul fewι fewΛ).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos subpolynomial))
    fun k => sparse k.1 k.2
  choose A B sparseA sparseB agree using agree
  classical
  have allowed : 2 ^ t * 2 ^ (ν / 8 + 692 * t + 1) ≤ 2 ^ (26 * ν / 100) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨inputs, few, sparseInputs, computes⟩ := shrinks t _ (by omega) short L row (2 ^ (ν / 8 + 692 * t + 1))
    (Fintype.card ι) (fewι.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
    (univ.image fun w ℓ => G w ℓ - A (w, ℓ) * B (w, ℓ)) card_image_le
    (forall_mem_image.2 fun w _ => ⟨fun ℓ => by
      have product := (sparseA (w, ℓ)).mul (sparseB (w, ℓ))
      simp only [sub_eq_add_neg]
      refine ((sparse w ℓ).rows.add (product.of_support fun _ _ h => by simp [h])).mono ?_
      rw [← pow_add, pow_succ, mul_two]
      exact Nat.add_le_add_right (Nat.pow_le_pow_right two_pos (by omega)) _, fun ℓ => agree (w, ℓ)⟩)
  have le : t ≤ ν := by omega
  exact ⟨Cell, inferInstance, fun w ℓ => A (w, ℓ), fun w ℓ => B (w, ℓ), inputs, thin,
    fun w ℓ => ⟨sparseA _, (sparseB _).mono (Nat.pow_le_pow_right two_pos (by omega))⟩,
    few.trans (Nat.mul_le_mul_left C le), fun x hx => rowSparse_mono allowed (sparseInputs x hx),
    (computes.relax subset_rfl (rowSparse_mono allowed) subset_rfl (by simp)).mono (by gcongr) (by omega)⟩

end RigidMatrices.SparseProgram
