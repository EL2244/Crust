import CliqueCounting.Model

/-!
# Matrix products

The black box of the paper multiplies square matrices. By padding and cutting into blocks it also gives rectangular products.
-/

namespace CliqueCounting.Model

open Complexity.WordRAM Finset
open Fintype (card)

variable {α τ : ℝ} {R : ℕ → Type} [∀ n, CommRing (R n)]

/-- The budget covers one product of an `I × J` matrix and a `J × K` matrix for each element of `B`. -/
def Product (M : Model α R) (B I J K : ℕ → Type) [∀ n, Stored (B n)] [∀ n, Stored (I n)] [∀ n, Stored (J n)] [∀ n, Stored (K n)]
    [∀ n, Fintype (J n)] : Prop :=
  ∀ (f : ∀ n, B n → I n → J n → R n) (g : ∀ n, B n → J n → K n → R n), M.Has₃ f → M.Has₃ g →
    M.Has₃ fun n b i k => ∑ j, f n b i j * g n b j k

/-- **The black box.** A product of two square matrices of order `s` costs `O(s ^ τ)`. -/
def Multiplies (M : Model α R) (τ : ℝ) : Prop :=
  ∀ ⦃B : ℕ → Type⦄ [∀ n, Stored (B n)] [∀ n, Fintype (B n)] ⦃s : ℕ → ℕ⦄, Listed (time α) B → Fast (time α) s → (∀ n, 0 < s n) →
    IsBigOPow (fun n => card (B n) * (s n : ℝ) ^ τ) α → M.Product B (Fin <| s ·) (Fin <| s ·) (Fin <| s ·)

/-- Schoolbook multiplication. -/
theorem multiplies_three (M : Model α R) : M.Multiplies 3 := by
  intro B _ _ s hB hs pos cost f g hf hg
  have terms : IsBigOPow (fun n => (card (B n × Fin (s n) × Fin (s n)) * card (Fin (s n)) : ℕ)) α :=
    cost.of_le fun n => by simp [pow_three, mul_assoc]
  exact M.has_sum (I := fun n => B n × Fin (s n) × Fin (s n)) (f := fun n p => f n p.1.1 p.1.2.1 p.2 * g n p.1.1 p.2 p.1.2.2)
    (hB.prod ((Listed.fin hs).prod (.fin hs))) (.fin hs)
    (terms.of_nat_le fun n => Nat.le_mul_of_pos_right _ (by simpa using pos n)) terms (.mul hf.entry hg.entry)

variable {M : Model α R}

theorem Multiplies.mono {σ : ℝ} (h : M.Multiplies τ) (le : τ ≤ σ) : M.Multiplies σ := fun _ _ _ _ hB hs pos cost =>
  h hB hs pos (cost.of_le fun n =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos n) le) (Nat.cast_nonneg _))

variable {B I J K I' J' K' : ℕ → Type} [∀ n, Stored (B n)] [∀ n, Stored (I n)] [∀ n, Stored (J n)] [∀ n, Stored (K n)]
  [∀ n, Stored (I' n)] [∀ n, Stored (J' n)] [∀ n, Stored (K' n)] [∀ n, Fintype (I n)] [∀ n, Fintype (J n)] [∀ n, Fintype (K n)]
  [∀ n, Fintype (I' n)] [∀ n, Fintype (J' n)] [∀ n, Fintype (K' n)]

/-- Smaller matrices are padded with zeros. -/
theorem Product.pad (h : M.Product B I' J' K') (hI : Embeds (time α) I I') (hJ : Embeds (time α) J J')
    (hK : Embeds (time α) K K') : M.Product B I J K := by
  intro f g hf hg
  obtain ⟨row, row?, hrow, hrow?, rows⟩ := hI
  obtain ⟨inner, inner?, -, hinner?, inners⟩ := hJ
  obtain ⟨col, col?, hcol, hcol?, cols⟩ := hK
  have padded := h _ _ (hf.pad hrow? hinner?) (hg.pad hinner? hcol?)
  refine Has.congr (padded.entry Lookup.self.fst (hrow.comp Lookup.self.snd.fst) (hcol.comp Lookup.self.snd.snd))
    fun n ⟨b, i, k⟩ => ?_
  simp only [(rows n).eq, (cols n).eq, Option.elim_some]
  refine Fintype.sum_of_injective (inner n) (inners n).injective _ _ (fun j' outside => ?_) fun j => by rw [(inners n).eq]; rfl
  rw [Option.eq_none_iff_forall_ne_some.2 fun j eq => outside ⟨j, (inners n j j').1 eq⟩]
  exact mul_zero _

variable [∀ n, Fintype (B n)]

/-- A product of block matrices is made of the products of all pairs of blocks that meet. -/
theorem Product.blocks (h : M.Product (fun n => B n × I' n × J' n × K' n) I J K)
    (entries : Listed (time α) fun n => B n × (I' n × I n) × K' n × K n) (inner : Listed (time α) J') (pos : ∀ n, 0 < card (J' n))
    (cost : IsBigOPow (fun n => (card (B n × (I' n × I n) × K' n × K n) * card (J' n) : ℕ)) α) :
    M.Product B (fun n => I' n × I n) (fun n => J' n × J n) fun n => K' n × K n := by
  intro f g hf hg
  have pieces := h (fun n c i j => f n c.1 (c.2.1, i) (c.2.2.1, j)) (fun n c j k => g n c.1 (c.2.2.1, j) (c.2.2.2, k))
    hf.entry hg.entry
  exact Has.congr (M.has_sum entries inner (cost.of_nat_le fun n => Nat.le_mul_of_pos_right _ (pos n)) cost
    (pieces.entry (i := fun _ p => (p.1.1, p.1.2.1.1, p.2, p.1.2.2.1)) (j := fun _ p => p.1.2.1.2) (k := fun _ p => p.1.2.2.2)))
    fun _ _ => Fintype.sum_prod_type _

/-- Rounding `N` up to a multiple of `s`. -/
theorem le_round (N : ℕ) {s : ℕ} (pos : 0 < s) : N ≤ (N / s + 1) * s := (mul_comm s _ ▸ Nat.lt_mul_div_succ N pos).le

theorem round_le {N s : ℕ} (le : s ≤ N) : (N / s + 1) * s ≤ 2 * N := by
  have := Nat.div_mul_le_self N s
  rw [Nat.add_one_mul]
  omega

/-- The number of cubes in a box, when their side is the shortest side of the box. -/
private theorem cubes_le {x y z s : ℕ} (pos : 0 < s) (hs : s = min x (min y z)) :
    (x / s + 1) * ((y / s + 1) * (z / s + 1)) * s ^ 2 ≤ 8 * (y * z + x * z + x * y) := by
  have box := Nat.mul_le_mul (round_le (show s ≤ x by omega))
    (Nat.mul_le_mul (round_le (show s ≤ y by omega)) (round_le (show s ≤ z by omega)))
  refine Nat.le_of_mul_le_mul_right (le_trans (le_of_eq (by ring)) (box.trans ?_)) pos
  obtain h | h | h : s = x ∨ s = y ∨ s = z := by omega
  all_goals clear hs box; subst h; grind

/-- **Rectangular products.** A product with the dimensions `n ^ i`, `n ^ j` and `n ^ k` breaks up into `n ^ (i + j + k - 3 m)`
products of square blocks of order `n ^ m`. Here `n ^ b` such products are made. -/
theorem Multiplies.product (h : M.Multiplies τ) (hτ : 2 ≤ τ) {b i j k : ℝ} (hB : Dim α B b) (hI : Dim α I i) (hJ : Dim α J j)
    (hK : Dim α K k) (m : ℝ) (fits : 0 ≤ m ∧ m ≤ i ∧ m ≤ j ∧ m ≤ k) (cost : b + (i + j + k - 3 * m) + m * τ ≤ α) :
    M.Product B I J K := by
  -- For `τ ≤ 3` larger blocks are better, so we may take the shortest dimension as their order `s`.
  wlog three : τ ≤ 3 generalizing τ
  · exact this M.multiplies_three (by norm_num) (by linarith [mul_le_mul_of_nonneg_left (not_le.1 three).le fits.1]) le_rfl
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, x = fun n => card (I n) + 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ, y = fun n => card (J n) + 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℕ, z = fun n => card (K n) + 1 := ⟨_, rfl⟩
  have fx : Fast (time α) x := hx ▸ hI.listed.fast_card.addNat (.const 1)
  have fy : Fast (time α) y := hy ▸ hJ.listed.fast_card.addNat (.const 1)
  have fz : Fast (time α) z := hz ▸ hK.listed.fast_card.addNat (.const 1)
  have ox : IsBigOPow (fun n => x n) i := hx ▸ hI.order.add (.const 1 hI.nonneg)
  have oy : IsBigOPow (fun n => y n) j := hy ▸ hJ.order.add (.const 1 hJ.nonneg)
  have oz : IsBigOPow (fun n => z n) k := hz ▸ hK.order.add (.const 1 hK.nonneg)
  let s (n : ℕ) := min (x n) (min (y n) (z n))
  have fs : Fast (time α) s := fx.minNat (fy.minNat fz)
  have pos (n) : 0 < s n := by simp [s, hx, hy, hz]
  obtain ⟨μ, os, hμ⟩ : ∃ μ, IsBigOPow (fun n => s n) μ ∧ m ≤ μ ∧ μ ≤ i ∧ μ ≤ j ∧ μ ≤ k :=
    ⟨_, ox.min (oy.min oz), by simp [fits]⟩
  have faces : IsBigOPow (fun n => (y n * z n + x n * z n + x n * y n : ℕ)) (i + j + k - μ) :=
    .add (.add ((oy.mul oz).mono (by linarith)) ((ox.mul oz).mono (by linarith))) ((ox.mul oy).mono (by linarith))
  have additions := hB.order.mul ((faces.const_mul 8).of_nat_le fun n => cubes_le (pos n) rfl)
  have saving := mul_nonneg (sub_nonneg.2 hμ.1) (sub_nonneg.2 three)
  have products := (additions.real_mul (os.rpow (sub_nonneg.2 hτ))).mono (b := α) (by linarith)
  have count {N : ℕ → ℕ} (hN : Fast (time α) N) := Listed.fin ((hN.divNat fs).addNat (.const 1))
  have side {N : ℕ → ℕ} (hN : Fast (time α) N) := (count hN).prod (.fin fs)
  have cubes := h (hB.listed.prod ((count fx).prod ((count fy).prod (count fz)))) fs pos (products.of_le fun n => by
    have : (0 : ℝ) < s n := Nat.cast_pos.2 (pos n)
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Real.rpow_sub this, Real.rpow_two]
    exact le_of_eq (by field_simp))
  refine (cubes.blocks (hB.listed.prod ((side fx).prod (side fz))) (count fy) (by simp)
    ((additions.mono (by linarith [mul_nonneg (fits.1.trans hμ.1) (sub_nonneg.2 hτ)])).of_nat_le fun n => ?_)).pad
    (hI.listed.embeds (side fx) fun n => ?_) (hJ.listed.embeds (side fy) fun n => ?_) (hK.listed.embeds (side fz) fun n => ?_)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin]
  · exact le_of_eq (by ring)
  all_goals exact le_trans (by simp [hx, hy, hz]) (le_round _ (pos n))

end CliqueCounting.Model
