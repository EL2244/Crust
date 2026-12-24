import QuantumEvenMansour.Embedding.Decompression
import QuantumEvenMansour.Basic.Reachable

/-! # Decompression with several rounds

A query touches one round, so the other rounds only multiply its error by a constant. -/

noncomputable section
namespace QuantumEvenMansour.Waves
open Equiv Finset
open Fintype (card)
open scoped BigOperators
variable {ρ X : Type} [Fintype X] {t : ℕ}

theorem small_of_few (few : Few X t) : Small X (t + 4) :=
  le_trans (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) few

variable [DecidableEq X] [Fintype ρ] [DecidableEq ρ]

/-- Compression is symmetric. -/
theorem sum_compress_mul (x : Point ρ X) (g w : Database ρ X → ℝ) :
    ∑ I, compress x g I * w I = ∑ I, compress x w I * g I := by
  let term (g w : Database ρ X → ℝ) (p : Database ρ X × Table X) : ℝ :=
    if forget x.2 p.2 = forget x.2 (p.1 x.1) then
      mirror x.2 (p.1 x.1) * (mirror x.2 p.2 * g (Function.update p.1 x.1 p.2)) * w p.1 else 0
  have unfolded (g w : Database ρ X → ℝ) : ∑ I, compress x g I * w I = ∑ I, g I * w I - ∑ p, term g w p := by
    rw [Fintype.sum_prod_type]
    simp only [compress, compressTable, Function.update_eq_self, sub_mul, sum_sub_distrib, term, ← sum_filter,
      mul_sum, sum_mul]
  have exchange : Function.Involutive fun p : Database ρ X × Table X => (Function.update p.1 x.1 p.2, p.1 x.1) :=
    fun p => by simp
  rw [unfolded, unfolded, ← exchange.bijective.sum_comp]
  refine congrArg₂ _ (sum_congr rfl fun _ _ => mul_comm _ _) (sum_congr rfl fun p _ => ?_)
  simp only [term, Function.update_self, Function.update_idem, Function.update_eq_self]
  exact if_congr eq_comm (by ring) rfl

/-- Being symmetric and unitary, it is an involution. -/
theorem compress_twice (x : Point ρ X) (g : Database ρ X → ℝ) : compress x (compress x g) = g := by
  have once := sqLen_compress x g
  have twice := sqLen_compress x (compress x g)
  have cross := sum_compress_mul x (compress x g) g
  simp only [sqLen, ← sq] at once twice cross
  have zero : ∑ I, (compress x (compress x g) I - g I) ^ 2 = 0 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
    linarith
  exact funext fun I =>
    sub_eq_zero.1 (sq_eq_zero_iff.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 zero I (mem_univ I)))

/-- `expand`, with the functions `k` in place of the waves of round `c`. -/
def expandWith (c : ρ) (k : Table X → Perm X → ℝ) (g : Database ρ X → ℝ) (P : ρ → Perm X) : ℝ :=
  ∑ I, g I * (k (I c) (P c) * ∏ c' ∈ univ.erase c, wave (I c') (P c'))

theorem expect_expandWith_le (small : Small X t) (c : ρ) {k : Table X → Perm X → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hk : Dominated (fun I : Table X => #I ≤ t) k fun _ => ε) {g : Database ρ X → ℝ} (hg : ∀ I, g I ≠ 0 → Bounded t I) :
    𝔼 P : ρ → Perm X, expandWith c k g P ^ 2 ≤ ε * 8 ^ card ρ * sqLen g := by
  have pick (a b : ρ → ℝ) : (∏ c', if c' = c then a c' else b c') = a c * ∏ c' ∈ univ.erase c, b c' := by
    rw [← mul_prod_erase _ _ (mem_univ c), ite_eq_left rfl, prod_congr rfl fun c' h => ite_eq_right (ne_of_mem_erase h)]
  have all := Dominated.pi (s := fun I : Table X => #I ≤ t) (k := fun c' I P => if c' = c then k I P else wave I P)
    (w := fun c' _ => if c' = c then ε else 8)
    (fun c' => by by_cases h : c' = c <;> simp only [h, ite_true, ite_false]; exacts [hk, dominated_wave small])
    (fun _ _ => ite_nonneg hε (by norm_num)) g fun I ne c => (hg I ne c).2
  simp only [pick, ← sum_mul, prod_const] at all
  rw [mul_comm] at all
  exact all.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_le_univ _)) hε) (sqLen_nonneg g))

theorem expand_compress (x : Point ρ X) (g : Database ρ X → ℝ) (P : ρ → Perm X) :
    expand (compress x g) P = expandWith x.1 (fun I P => compressTable x.2 (wave · P) I) g P := by
  rw [expand, sum_compress_mul]
  refine sum_congr rfl fun I _ => ?_
  have factor (J : Table X) :
      ∏ c, wave (Function.update I x.1 J c) (P c) = wave J (P x.1) * ∏ c ∈ univ.erase x.1, wave (I c) (P c) := by
    rw [← mul_prod_erase _ _ (mem_univ x.1), Function.update_self]
    exact congrArg _ (prod_congr rfl fun c h => by rw [Function.update_of_ne (ne_of_mem_erase h)])
  simp only [compress, compressTable, factor, ← mul_assoc, ← sum_mul]
  ring

/-- The function that stands for a database which has been decompressed at `x`. It plays the part of Kim's W_x†. -/
def expandPinned (x : Point ρ X) : (Database ρ X → ℝ) → (ρ → Perm X) → ℝ := expandWith x.1 (pinnedWave x.2)

/-- On a decompressed database, reading is exactly querying. -/
theorem expandPinned_read (x : Point ρ X) (φ : X → ℝ) (g : Database ρ X → ℝ) (P : ρ → Perm X) :
    expandPinned x (fun I => read x.2 φ (I x.1) * g I) P = φ (answer P x) * expandPinned x g P := by
  simp only [expandPinned, expandWith, mul_sum, answer]
  refine sum_congr rfl fun I _ => ?_
  linear_combination (g I * ∏ c ∈ univ.erase x.1, wave (I c) (P c)) * read_mul_pinnedWave x.2 φ (I x.1) (P x.1)

/-- A decompressed database and its compression stand for almost the same function. -/
theorem expandPinned_close (small : Small X t) (x : Point ρ X) {g : Database ρ X → ℝ} (hg : ∀ I, g I ≠ 0 → Bounded t I) :
    𝔼 P : ρ → Perm X, (expand (compress x g) P - expandPinned x g P) ^ 2 ≤ 27 / card X * 8 ^ card ρ * sqLen g := by
  refine le_of_eq_of_le (expect_congr rfl fun P _ => ?_)
    (expect_expandWith_le small x.1 (by positivity) (dominated_error x.2 small) hg)
  simp only [expand_compress, expandPinned, expandWith, error, sub_mul, mul_sub, sum_sub_distrib]

end QuantumEvenMansour.Waves
