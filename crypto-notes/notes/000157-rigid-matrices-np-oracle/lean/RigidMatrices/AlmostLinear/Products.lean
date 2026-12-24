import RigidMatrices.AlmostLinear.SparseProducts
import RigidMatrices.AlmostLinear.Verifiable

/-!
# Thin products are cheap in bulk

`K` thin matrices fit side by side in one square matrix. So one multiplication gives `K` products, provided that the
results are thin as well. These are the two formats in the paper's lemma on trace queries. All numbers are taken modulo
`p ^ a`, where `a` is polylogarithmic, and are multiplied bit by bit.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

variable {ν : ℕ}

/-! ## Batches -/

/-- The `K` members of a batch. -/
abbrev Batch (ν : ℕ) : Type := Fin (2 ^ logRatio ν)

theorem ratio_mul_rank (ν : ℕ) : 2 ^ logRatio ν * 2 ^ logRank ν = 2 ^ ν := by rw [← Nat.pow_add, (parameters ν).1]

/-- Column `c` of member `x`, among the columns of a square matrix. -/
def place (x : Batch ν) (c : Fin (2 ^ logRank ν)) : Fin (2 ^ ν) :=
  ⟨c + 2 ^ logRank ν * x, ratio_mul_rank ν ▸ (finProdFinEquiv (x, c)).2⟩

/-- The member that owns a column of the square matrix. -/
def memberAt (v : Fin (2 ^ ν)) : Batch ν := ⟨v / 2 ^ logRank ν, (v.cast (ratio_mul_rank ν).symm).divNat.2⟩

/-- Which of that member's columns it is. -/
def columnAt (v : Fin (2 ^ ν)) : Fin (2 ^ logRank ν) := ⟨v % 2 ^ logRank ν, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The batch fills the square matrix exactly. -/
def placeEquiv : Batch ν × Fin (2 ^ logRank ν) ≃ Fin (2 ^ ν) := finProdFinEquiv.trans (finCongr (ratio_mul_rank ν))

@[simp] theorem memberAt_place (x : Batch ν) (c) : memberAt (place x c) = x :=
  congrArg Prod.fst (placeEquiv.symm_apply_apply (x, c))

@[simp] theorem columnAt_place (x : Batch ν) (c) : columnAt (place x c) = c :=
  congrArg Prod.snd (placeEquiv.symm_apply_apply (x, c))

theorem sum_place (f : Fin (2 ^ ν) → ℕ) : ∑ v, f v = ∑ c, ∑ x, f (place x c) := by
  rw [← placeEquiv.sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

/-- The members of a batch, next to each other. -/
def sideBySide {R : Type} (U : Batch ν → Thin ν R) : Square (2 ^ ν) R := .of fun u v => U (memberAt v) u (columnAt v)

/-- A batch of `r × r` matrices, on the diagonal. -/
def alongDiagonal (W : Batch ν → Square (2 ^ logRank ν) ℕ) : Square (2 ^ ν) ℕ :=
  .of fun t v => if memberAt t = memberAt v then W (memberAt v) (columnAt t) (columnAt v) else 0

theorem sideBySide_mul_alongDiagonal (A : Batch ν → Thin ν ℕ) (W) :
    sideBySide A * alongDiagonal W = sideBySide fun x => A x * W x := by
  ext u v
  rw [Matrix.mul_apply, sum_place]
  simp [sideBySide, alongDiagonal, Matrix.mul_apply]

theorem diagonal_block (B U : Batch ν → Thin ν ℕ) (x c c') :
    ((sideBySide B)ᵀ * sideBySide U) (place x c) (place x c') = ((B x)ᵀ * U x) c c' := by
  simp [sideBySide, Matrix.mul_apply]

/-- A thin matrix, padded with zeros to a square one. -/
def squared (A : Thin ν ℕ) : Square (2 ^ ν) ℕ := sideBySide fun x => if x = 0 then A else 0

theorem squared_mul_squared (A B : Thin ν ℕ) : squared A * (squared B)ᵀ = A * Bᵀ := by
  ext u v
  rw [Matrix.mul_apply, sum_place]
  refine sum_congr rfl fun c _ => (sum_eq_single_of_mem 0 (mem_univ _) fun x _ ne => ?_).trans ?_ <;>
    simp [squared, sideBySide, *]

/-! ## Multiplying bit by bit -/

/-- Bit `i` of each entry. -/
def bitPlane {P : ℕ} (A : Square (2 ^ ν) (Fin P)) (i : ℕ) : BitMatrix ν := .of fun u v => (A u v).val.testBit i

theorem sum_bitProduct {P b : ℕ} (short : P ≤ 2 ^ b) (A B : Square (2 ^ ν) (Fin P)) (u v) :
    ∑ i : Fin b, ∑ j : Fin b, 2 ^ i.val * 2 ^ j.val * bitProduct (bitPlane A i) (bitPlane B j) u v =
      (naturals A * naturals B) u v := by
  have digits (x : Fin P) : ∑ i : Fin b, 2 ^ i.val * (x.val.testBit i).toNat = x :=
    ((mod_two_pow_eq_sum x b).trans (sum_range _)).symm.trans (Nat.mod_eq_of_lt (x.2.trans_le short))
  simp only [bitProduct, bitPlane, naturals, Matrix.mul_apply, map_apply, of_apply, Finset.mul_sum,
    sum_comm (s := (univ : Finset (Fin b))) (t := (univ : Finset (Fin (2 ^ ν))))]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← digits (A u t), ← digits (B t v), sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-! ## Verifiable products -/

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Context Γ] {a : Γ → ℕ}

/-- One multiplication gate. -/
theorem verifiable_bitProduct {A B : ∀ γ : Γ, BitMatrix (logOrder γ)}
    {C : ∀ γ : Γ, Square (2 ^ logOrder γ) (Fin (2 ^ (logOrder γ + 1)))} (hA : Accessible A := by checkable)
    (hB : Accessible B := by checkable) (hC : Accessible C := by checkable) :
    Verifiable p fun γ => ∀ u v, (C γ u v).val = bitProduct (A γ) (B γ) u v :=
  (Verifiable.of_hasSize (.gate (g := fun γ => ⟨A γ, B γ, C γ⟩) (by checkable))).congr
    (by simp [Gate.Correct, Nat.ModEq])

/-- A product of two square matrices takes one gate for each pair of bits. -/
theorem verifiable_product {A B : ∀ γ : Γ, Square (2 ^ logOrder γ) ℕ} {C : ∀ γ, Square (2 ^ logOrder γ) (Fin (p ^ a γ))}
    (hA : Accessible A := by checkable) (hB : Accessible B := by checkable) (hC : Accessible C := by checkable)
    (ha : Accessible a := by checkable) (few : Polylog a := by checkable) :
    Verifiable p fun γ => Agrees (C γ) (A γ * B γ) := by
  refine .by_way_of
    (fun γ (Z : Fin (p * a γ) → Fin (p * a γ) → Square (2 ^ logOrder γ) (Fin (2 ^ (logOrder γ + 1)))) => ∀ i j u v,
      (Z i j u v).val = bitProduct (bitPlane (reduced (p ^ a γ) (A γ)) i) (bitPlane (reduced (p ^ a γ) (B γ)) j) u v)
    (fun γ Z => ∀ u v, (C γ u v).val = (∑ i, ∑ j, 2 ^ i.val * 2 ^ j.val * (Z i j u v).val) % p ^ a γ)
    (.all (.all verifiable_bitProduct)) (.of_checkable (by checkable))
    (fun γ => ⟨fun _ _ => .of fun u v => ⟨_, bitProduct_lt _ _ u v⟩, fun _ _ _ _ => rfl⟩) fun γ Z products => ?_
  have short : p ^ a γ ≤ 2 ^ (p * a γ) := Nat.pow_mul .. ▸ Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  simp only [products, sum_bitProduct short]
  show _ ↔ Agrees _ _
  simp [agrees_iff]

/-- The products `Bᵀ U` are the diagonal blocks of one product. -/
theorem verifiable_small_products {B U : ∀ γ : Γ, Batch (logOrder γ) → Thin (logOrder γ) ℕ}
    {Z : ∀ γ, Batch (logOrder γ) → Square (2 ^ logRank (logOrder γ)) (Fin (p ^ a γ))}
    (hB : Accessible B := by checkable) (hU : Accessible U := by checkable) (hZ : Accessible Z := by checkable)
    (ha : Accessible a := by checkable) (few : Polylog a := by checkable) :
    Verifiable p fun γ => ∀ x, Agrees (Z γ x) ((B γ x)ᵀ * U γ x) := by
  refine .by_way_of
    (fun γ (C : Square (2 ^ logOrder γ) (Fin (p ^ a γ))) => Agrees C ((sideBySide (B γ))ᵀ * sideBySide (U γ)))
    (fun γ C => ∀ x c c', (Z γ x c c').val = C (place x c) (place x c'))
    verifiable_product (.of_checkable (by checkable [parameters_on Γ])) (fun _ => ⟨_, agrees_reduced _⟩)
    fun γ C product => ?_
  simp only [product _ _, diagonal_block, Agrees]

/-- The products `A W` come from one product with a block diagonal matrix. -/
theorem verifiable_thin_products {A : ∀ γ : Γ, Batch (logOrder γ) → Thin (logOrder γ) ℕ}
    {W : ∀ γ : Γ, Batch (logOrder γ) → Square (2 ^ logRank (logOrder γ)) ℕ}
    {V : ∀ γ, Batch (logOrder γ) → Thin (logOrder γ) (Fin (p ^ a γ))}
    (hA : Accessible A := by checkable) (hW : Accessible W := by checkable) (hV : Accessible V := by checkable)
    (ha : Accessible a := by checkable) (few : Polylog a := by checkable) :
    Verifiable p fun γ => ∀ x, Agrees (V γ x) (A γ x * W γ x) := by
  have product : Verifiable p fun γ => Agrees (sideBySide (V γ)) (sideBySide (A γ) * alongDiagonal (W γ)) :=
    verifiable_product
  refine product.congr fun γ => ?_
  rw [sideBySide_mul_alongDiagonal]
  exact ⟨fun h u v => h _ u _, fun h x u c => by simpa [sideBySide] using h u (place x c)⟩

/-- One description can be unpacked. The paper calls this (Evaluation). -/
theorem verifiable_value {F : ∀ γ : Γ, Description p (logOrder γ)} {C : ∀ γ, Square (2 ^ logOrder γ) (Fin (p ^ a γ))}
    (hF : Accessible F := by checkable) (hC : Accessible C := by checkable) (ha : Accessible a := by checkable)
    (few : Polylog a := by checkable) : Verifiable p fun γ => Agrees (C γ) (F γ).value := by
  have := parameters_on Γ
  refine .by_way_of (fun γ (part : Bool → Square (2 ^ logOrder γ) (Fin (p ^ a γ))) =>
      Agrees (part false) (Terms.product (F γ).sparse false (.identity p _)).value ∧
      Agrees (part true) (squared (naturals (F γ).left) * (squared (naturals (F γ).right))ᵀ))
    (fun γ part => Agrees (C γ) (naturals (part false) + naturals (part true)))
    (.and (.of_checkable (by checkable [Terms.checkable_agrees])) verifiable_product) (.of_checkable (by checkable))
    (fun _ => ⟨fun b => cond b _ _, agrees_reduced _, agrees_reduced _⟩) fun γ part ⟨sparse, lowRank⟩ => ?_
  simp only [agrees_iff, Description.value, residues_add, sparse.eq, lowRank.eq, squared_mul_squared,
    Terms.value_product, Listing.value_identity, Matrix.mul_one]
  rfl

end RigidMatrices.AlmostLinear
