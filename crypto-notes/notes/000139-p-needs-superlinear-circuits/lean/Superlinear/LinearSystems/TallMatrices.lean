import Superlinear.LinearSystems.BilinearAlgorithm
import Shared.Complexity.Circuit.Boolean

/-! # Multiplying a very tall matrix by a fixed one (Section 21.3)

The change of basis applies one `h` by `h` matrix to every word. Done word by word, this would take `h` gates for each
bit. By the theorem of Lotti and Romani, O(h ^ ε) gates for each bit suffice if there are enough words. We prove it over
F₂ and for a fixed square matrix, by Strassen's recursion on the algorithm with nine products for each entry. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset

/-- With `s` gates, the rows indexed by `R` can be multiplied by any fixed `I` by `J` matrix. -/
def Multiplies (R I J : Type) [Fintype R] [Fintype I] [Fintype J] (s : ℕ) : Prop :=
  ∀ A : I → J → F2, HasCirc (fun (Y : R → I → F2) r j => ∑ i, Y r i * A i j) s

variable {R R' I I' J J' X β : Type} [Fintype R] [Fintype R'] [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
  [Fintype X] [Fintype β] {s t : ℕ}

theorem Multiplies.mono (h : Multiplies R I J s) (hs : s ≤ t) : Multiplies R I J t := fun A => (h A).mono hs

/-- Smaller matrices can be padded with zeros. -/
theorem Multiplies.shrink (h : Multiplies R' I' J' s) (hR : Fintype.card R ≤ Fintype.card R')
    (hI : Fintype.card I ≤ Fintype.card I') (hJ : Fintype.card J ≤ Fintype.card J') : Multiplies R I J s := by
  obtain ⟨row⟩ := Function.Embedding.nonempty_of_card_le hR
  obtain ⟨inner⟩ := Function.Embedding.nonempty_of_card_le hI
  obtain ⟨column⟩ := Function.Embedding.nonempty_of_card_le hJ
  intro A
  have padding : IsProj fun Y : R → I → F2 => Function.extend row (fun r => Function.extend inner (Y r) 0) 0 :=
    .extend _ (.pi fun r => .extend _ (.apply r) (.const _)) (.const _)
  have reading : IsProj fun (Z : R' → J' → F2) r j => Z (row r) (column j) := by fun_prop
  have padded := h (Function.extend inner (fun i => Function.extend column (A i) 0) 0)
  refine (reading.comp_circ (padded.comp_proj padding)).congr fun Y => funext₂ fun r j => ?_
  refine Fintype.sum_of_injective inner inner.injective _ _ (fun i' outside => ?_) fun i => ?_
  · rw [row.injective.extend_apply, Function.extend_apply' _ _ _ outside]
    exact zero_mul _
  · simp only [row.injective.extend_apply, inner.injective.extend_apply, column.injective.extend_apply]

/-- Many rows are multiplied in groups of the given size. Filling up the last group at most doubles their number. -/
theorem Multiplies.many_rows {size : ℕ} (h : Multiplies (Fin size) I J (size * s)) (pos : 0 < size)
    (many : size ≤ Fintype.card R) : Multiplies R I J (2 * Fintype.card R * s) := by
  obtain ⟨g, cover, waste⟩ : ∃ g, Fintype.card R ≤ g * size ∧ g * size ≤ 2 * Fintype.card R := by
    have := Nat.div_add_mod' (Fintype.card R) size
    have := Nat.mod_lt (Fintype.card R) pos
    exact ⟨Fintype.card R / size + 1, by rw [Nat.succ_mul]; omega⟩
  have groups : Multiplies (Fin g × Fin size) I J (Fintype.card (Fin g) * (size * s)) := fun A =>
    IsProj.comp_circ (g := fun (Z : Fin g → Fin size → J → F2) (p : Fin g × Fin size) => Z p.1 p.2) (by fun_prop)
      (.pi_const fun a => (h A).comp_proj (f := fun (Y : Fin g × Fin size → I → F2) r => Y (a, r)) (by fun_prop))
  refine (groups.shrink (by simpa using cover) le_rfl le_rfl).mono ?_
  rw [Fintype.card_fin, ← mul_assoc]
  exact Nat.mul_le_mul_right s waste

/-- **One level of the recursion.** A bilinear algorithm may be applied to blocks. Each of its products then costs one
multiplication of blocks, and at most two additions for each entry of the whole matrix. -/
theorem Multiplies.blocks [DecidableEq R] [DecidableEq β] (B : BilinearAlgorithm X R β) (h : Multiplies R' I I s) :
    Multiplies (R × R') (β × I) (β × I)
      (Fintype.card X * (s + 2 * (Fintype.card (R × R') * Fintype.card (β × I)))) := fun A => by
  -- Add up blocks of the tall matrix. The sums of blocks of the fixed matrix cost nothing.
  have forms (x : X) : HasCirc (fun (Y : R × R' → β × I → F2) r i => ∑ y, B.left x y * Y (y.1, r) (y.2, i)) _ :=
    .pi_const fun r => .pi_const fun i => .sum (s := 0) univ fun y _ => (IsProj.const_mul _ (by fun_prop)).hasCirc
  -- Multiply these sums,
  have products := HasCirc.pi_const (f := fun (Y : R × R' → β × I → F2) x r j =>
      ∑ i, (∑ y, B.left x y * Y (y.1, r) (y.2, i)) * ∑ a, B.right x a * A (a.1, i) (a.2, j))
    fun x => (h fun i j => ∑ a, B.right x a * A (a.1, i) (a.2, j)).comp (forms x)
  -- and add up the products.
  have results :
      HasCirc (fun (Z : X → R' → I → F2) (r : R × R') (j : β × I) => ∑ x, B.out x (r.1, j.1) * Z x r.2 j.2) _ :=
    .pi_const fun r => .pi_const fun j => .sum (s := 0) univ fun x _ => (IsProj.const_mul _ (by fun_prop)).hasCirc
  refine ((results.comp products).congr fun Y => funext₂ fun r j => ?_).mono (le_of_eq ?_)
  · rw [Fintype.sum_prod_type_right, sum_congr rfl fun x _ => mul_sum _ _ (B.out x _),
      sum_comm (s := (univ : Finset X))]
    exact sum_congr rfl fun i _ =>
      (B.computes (r.1, j.1) (fun y => Y (y.1, r.2) (y.2, i)) fun a => A (a.1, i) (a.2, j.2)).symm
  · simp only [card_univ, Fintype.card_prod, len_F2]
    ring

/-- **The recursion.** Start from the algorithm for `b` columns, which has some number of rows. After `k` levels, the
number of gates for each entry is `(k + 1) * 9 ^ k` times a constant. Only the constant depends on `b`. -/
theorem exists_multiplies_pow {b : ℕ} (hb : 0 < b) : ∃ rows > 0, ∀ k,
    Multiplies (Fin (rows ^ k)) (Fin (b ^ k)) (Fin (b ^ k)) (2 * (k + 1) * (9 * (rows * b)) ^ (k + 1)) := by
  haveI : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have few := TallProduct.card_products_le (β := Fin b)
  have hrows : 0 < Fintype.card (TallProduct.Row (Fin b)) :=
    Fintype.card_pos_iff.2 ⟨⟨⟨0, hb⟩, fun _ => (⟨0, hb⟩, ⟨0, hb⟩)⟩⟩
  generalize card : Fintype.card (TallProduct.Row (Fin b)) = rows at few hrows
  rw [Fintype.card_fin] at few
  refine ⟨rows, hrows, fun k => ?_⟩
  induction k with
  | zero =>
    refine fun A => (HasCirc.pi_const fun r => .pi_const fun j => .sum univ fun i _ =>
      IsProj.op (· * ·) (by fun_prop) (.const (A i j))).mono ?_
    have := Nat.mul_pos hrows hb
    simp only [card_univ, Fintype.card_fin, pow_zero, len_F2, Nat.zero_add, pow_one]
    omega
  | succ k ih =>
    have height : Fintype.card (TallProduct.Row (Fin b) × Fin (rows ^ k)) = Fintype.card (Fin (rows ^ (k + 1))) := by
      simp only [Fintype.card_prod, card, Fintype.card_fin, pow_succ']
    have width : Fintype.card (Fin b × Fin (b ^ k)) = Fintype.card (Fin (b ^ (k + 1))) := by
      simp only [Fintype.card_prod, Fintype.card_fin, pow_succ']
    refine ((ih.blocks (TallProduct.algorithm (Fin b))).shrink height.ge width.ge width.ge).mono ?_
    rw [height, width, Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    calc _ ≤ 9 * (rows * b) * (2 * (k + 1) * (9 * (rows * b)) ^ (k + 1) + 2 * (9 * (rows * b)) ^ (k + 1)) :=
          Nat.mul_le_mul few (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _)) _)
      _ = _ := by generalize 9 * (rows * b) = ρ; ring

/-- If `h ≤ d ^ e`, then at most `log d + 1` levels with the base `b = 2 ^ (e + 1)` reach the width `h`. -/
theorem exists_levels {b e d h : ℕ} (hb : b = 2 ^ (e + 1)) (hd : 0 < d) (hh : 0 < h) (small : h ≤ d ^ e) :
    ∃ k, h ≤ b ^ k ∧ b ^ k ≤ h * b ∧ 2 ^ k ≤ d * 2 := by
  have base : 1 < b := hb ▸ Nat.one_lt_two_pow (by omega)
  have below := Nat.pow_log_le_self b hh.ne'
  have few : 2 ^ Nat.log b h ≤ d := (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero e)).1 <|
    calc (2 ^ Nat.log b h) ^ (e + 1) = b ^ Nat.log b h := by rw [pow_right_comm, ← hb]
      _ ≤ d ^ (e + 1) := below.trans (small.trans (Nat.pow_le_pow_right hd (by omega)))
  exact ⟨Nat.log b h + 1, (Nat.lt_pow_succ_log_self base h).le, Nat.mul_le_mul_right b below,
    Nat.mul_le_mul_right 2 few⟩

/-- Let `h` be at most `d ^ e`. Then `d ^ c` or more words of `h` bits can be multiplied by any fixed matrix with
`c * d ^ 5` gates for each bit. -/
def TallProductsAreCheap (e c : ℕ) : Prop :=
  ∀ d h : ℕ, 2 ≤ d → 0 < h → h ≤ d ^ e → ∀ (P : Type) [Fintype P], d ^ c ≤ Fintype.card P →
    Multiplies P (Fin h) (Fin h) (c * d ^ 5 * (Fintype.card P * h))

/-- **The theorem of Lotti and Romani**, for a fixed square matrix over F₂. The point is that the exponent 5 does not
depend on `e`: for `h = d ^ e` the overhead is O(h ^ (5 / e)). -/
theorem tall_multiplication (e : ℕ) : ∃ c, TallProductsAreCheap e c := by
  obtain ⟨b, hb⟩ : ∃ b, b = 2 ^ (e + 1) := ⟨_, rfl⟩
  have base : 0 < b := hb ▸ Nat.two_pow_pos _
  obtain ⟨rows, hrows, recursion⟩ := exists_multiplies_pow base
  -- The constant collects the factors of the last calculation below.
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * 18 * 2 ^ 5 * (b * b) * rows := ⟨_, rfl⟩
  refine ⟨c, fun d h hd hh small P _ many => ?_⟩
  obtain ⟨k, above, close, levels⟩ := exists_levels hb (by omega) hh small
  -- There are enough words for the recursion,
  have enough : rows ^ k ≤ Fintype.card P := calc
    rows ^ k ≤ (2 ^ rows) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
    _ = (2 ^ k) ^ rows := pow_right_comm _ _ _
    _ ≤ (d ^ 2) ^ rows := Nat.pow_le_pow_left (levels.trans (by rw [sq]; exact Nat.mul_le_mul_left d hd)) _
    _ ≤ d ^ c := by
      have := Nat.mul_pos base base
      rw [← pow_mul, hc]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    _ ≤ _ := many
  -- and its overhead is a fixed power of `d`.
  have overhead : (k + 1) * 9 ^ k ≤ (d * 2) ^ 5 := calc
    (k + 1) * 9 ^ k ≤ 2 ^ k * (2 ^ 4) ^ k := Nat.mul_le_mul Nat.lt_two_pow_self (Nat.pow_le_pow_left (by norm_num) k)
    _ = (2 ^ k) ^ 5 := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_left levels 5
  have group : Multiplies (Fin (rows ^ k)) (Fin h) (Fin h) (rows ^ k * (18 * rows * b * (b ^ k * ((k + 1) * 9 ^ k)))) :=
    ((recursion k).shrink le_rfl (by simpa using above) (by simpa using above)).mono
      (le_of_eq (by rw [pow_succ, mul_pow, mul_pow]; ring))
  refine (group.many_rows (Nat.pow_pos hrows) enough).mono ?_
  calc _ ≤ 2 * Fintype.card P * (18 * rows * b * (h * b * (d * 2) ^ 5)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul close overhead))
    _ = c * d ^ 5 * (Fintype.card P * h) := by rw [hc]; ring

end Superlinear.LinearSystems
