import Shared.Cryptography.OneWay.Losses
import Shared.Cryptography.OneWay.NextBits
import Shared.Cryptography.OneWay.Staircase
import Shared.Probability.Concentration.Hoeffding

/-!
# A generator from a one-way function, at one length

The two halves are joined, and the numbers are chosen. The generator depends only on `f`, and not on how hard `f` is.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

/-- Guessing a preimage succeeds with probability at least one over the number of inputs. -/
theorem OneWay.one_div_card_le {X Y : Type} [Bits X] [Bits Y] [Fintype X] [Nonempty X] {f : X → Y} {S : ℕ} {ε : ℝ}
    (h : OneWay f S ε) : 1 / Fintype.card X ≤ ε :=
  let ⟨x⟩ := ‹Nonempty X›
  (mass_unif x).ge.trans ((Law.mass_le_pr _ (E := fun x' => f x = f x') rfl).trans (h _ (IsProj.const x).hasCirc))

namespace Hill
variable {n m : ℕ}

/-- The number of copies that start in each column. -/
def copies (n : ℕ) : ℕ := 2 * (3 * n + 1) * (n + 1)

/-- The number of bits in a full column. -/
def height (n : ℕ) : ℕ := (3 * n + 1) * copies n

/-- A column yields one bit more than the secret coins of the copies that start in it. -/
def yield (n : ℕ) : ℕ := copies n * n + 1

/-- There are enough full columns to make up for the two ends of the staircase. -/
def columns (n : ℕ) : ℕ := height n * n + 1

/-- The seed is the hashing matrix, and public vectors and an input of `f` for each copy. -/
abbrev Seed (n m : ℕ) : Type :=
  Hash (3 * n + 1) (copies n) (yield n) × (Fin (columns n + (3 * n + 1)) × Fin (copies n) → Rows n m × Str n)

abbrev Output (n m : ℕ) : Type :=
  (Hash (3 * n + 1) (copies n) (yield n) × (Fin (columns n + (3 * n + 1)) × Fin (copies n) → Rows n m)) ×
    (Fin (columns n) → Str (yield n))

/-- The generator that is built from `f`. -/
def generator (f : Str n → Str m) : Seed n m → Output n m := staircase (stream f) (columns n) (copies n) (yield n)

/-- It stretches its seed by one bit. -/
theorem len_output (n m : ℕ) : len (Output n m) = len (Seed n m) + 1 := by
  simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
  simp only [columns, yield, height]
  ring

/-- It calls `f` once for each copy, and otherwise takes inner products. -/
theorem hasCirc_generator {f : Str n → Str m} {c : ℕ} (hf : HasCirc f c) : HasCirc (generator f)
    ((columns n + (3 * n + 1)) * copies n * (c + (3 * n + 1) * (2 * (m + n))) + columns n * (yield n * (2 * height n))) := by
  have one : HasCirc (stream f) (c + (3 * n + 1) * (2 * (m + n))) :=
    ((hf.comp_proj IsProj.id.snd).share (g := fun (q : (Rows n m × Str n) × Str m) (i : Fin (3 * n + 1)) =>
        q.1.1 i ⬝ᵥ if i.val < n then Sum.elim q.2 fun _ => 0 else Sum.elim (fun _ => 0) q.1.2)
      (HasCirc.pi_const fun i => hasCirc_dotProduct_of_isProj (by fun_prop)
        (.ite _ (IsProj.id.snd.sumElim (.const _)) ((IsProj.const _).sumElim IsProj.id.fst.snd)))).mono (by simp)
  have all := HasCirc.pi_const fun b => one.comp_proj (f := fun ω : Seed n m => ω.2 b) (by fun_prop)
  have hashes := HasCirc.pi_const fun c => HasCirc.pi_const fun a => hasCirc_dotProduct_of_isProj
    (r := fun q : Seed n m × (Fin (columns n + (3 * n + 1)) × Fin (copies n) → Str (3 * n + 1)) => q.1.1 a)
    (x := fun q p => q.2 (copyAt c p) p.1) (by fun_prop) (by fun_prop)
  refine (all.share (HasCirc.prodMk (f := fun q => (q.1.1, fun b => (q.1.2 b).1)) (s := 0) (IsProj.hasCirc (by fun_prop))
    hashes)).mono ?_
  simp [height]

/-- By Hoeffding's inequality, a column rarely has too few fresh bits. -/
theorem pr_few_fresh_le (f : Str n → Str m) {k : ℕ} (hk : k ≤ n) :
    ((unif (Fin (3 * n + 1) × Fin (copies n) → Rows n m × Str n)).pr fun w =>
      #{p | Fresh f k p.1 (w p).2} < yield n + 2 * k) ≤ 1 / 2 ^ k := by
  let X (p : Fin (3 * n + 1) × Fin (copies n)) (w : Rows n m × Str n) : ℝ := if Fresh f k p.1 w.2 then 1 else 0
  have tail := Law.hoeffding_lower (μ := fun _ => unif (Rows n m × Str n)) (S := univ) (X := X) (l := fun _ => 0)
    (u := fun _ => 1) (t := (3 * n + 1) * (n + 1)) (fun _ _ _ _ => by simp only [X]; split_ifs <;> norm_num) (by positivity)
  have half : (copies n : ℝ) = 2 * ((3 * n + 1) * (n + 1)) := by simp [copies, mul_assoc]
  have mean : (copies n * (n + 1) : ℝ) ≤ ∑ p, (unif (Rows n m × Str n)).ex (X p) := by
    rw [← Law.ex_sum]
    refine Law.const_le_ex _ fun w => ?_
    rw [Fintype.sum_prod_type_right]
    simp only [X, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_left (copies n) (lt_card_fresh f hk w.2)
  rw [unif_fun]
  refine ((Law.pr_mono _ fun w few => ?_).trans tail).trans (exp_neg_le_one_div_two_pow ?_)
  · have few : (#{p | Fresh f k p.1 (w p).2} : ℝ) ≤ copies n * n + 2 * n := by
      exact_mod_cast (by unfold yield at few; omega : #{p | Fresh f k p.1 (w p).2} ≤ copies n * n + 2 * n)
    rw [show ∑ p, X p (w p) = #{p | Fresh f k p.1 (w p).2} from sum_boole ..]
    nlinarith [sq_nonneg (n : ℝ), (n.cast_nonneg : (0 : ℝ) ≤ n)]
  · refine le_trans (by exact_mod_cast hk.trans n.le_succ : (k : ℝ) ≤ n + 1) (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, sub_zero]
    push_cast [half]
    field_simp

/-- The accuracy of Goldreich–Levin that is needed against attackers of size `S`. -/
def accuracy (n S : ℕ) : ℕ := 2 * (columns n * height n) * S

/-- A lower bound on `2 ^ k`, where `k` is the number of bits to spare. -/
def margin (n m S : ℕ) : ℕ := 4 * S * (columns n * (height n * ((m + n) * accuracy n S ^ 2 + 1) + 1))

/-- The size of the inverter that results from a distinguisher of size `S`. -/
def size (n m S : ℕ) : ℕ :=
  glSize (m + n) (S + columns n * (yield n * (2 * height n)) + yield n * height n) (accuracy n S) + (3 * n + 1) * (m + n)

/-- That inverter succeeds with probability above `1 / loss n m S`. -/
def loss (n m S : ℕ) : ℕ := (2 * (margin n m S + 1)) ^ 2

end Hill

open Hill in
/-- **Håstad, Impagliazzo, Levin and Luby, at one length.** Both `size` and `loss` are polynomials in `n`, `m` and `S`. -/
theorem OneWay.pseudorandom_hill {n m S : ℕ} {f : Str n → Str m} {ε : ℝ} (h : OneWay f (Hill.size n m S) ε) (hS : 0 < S)
    (small : loss n m S * ε ≤ 1) : Pseudorandom (law (generator f)) S (1 / S) := by
  obtain ⟨k, lower, upper⟩ : ∃ k, margin n m S ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * (margin n m S + 1) :=
    ⟨_, (Nat.lt_pow_succ_log_self one_lt_two _).le,
      (pow_succ' 2 _).trans_le (Nat.mul_le_mul_left 2 (Nat.pow_log_le_add_one 2 _))⟩
  have guess : 1 / 2 ^ n ≤ ε := by simpa using h.one_div_card_le
  have hε : ε ≤ 1 / (2 ^ k) ^ 2 := by
    rw [le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left upper 2)
      (le_trans (by positivity) guess)).trans small
  have hk : k ≤ n := by
    have le := le_of_one_div_le_one_div (by positivity) (guess.trans hε)
    rw [← pow_mul, pow_le_pow_iff_right₀ one_lt_two] at le
    omega
  have tall : 0 < height n := by unfold height copies; positivity
  have wide : 0 < columns n := Nat.succ_pos _
  have hM : 0 < accuracy n S := by unfold accuracy; positivity
  refine Indist.mono (pseudorandom_staircase (good := fun i w => Fresh f k i w.2)
    (indist_stream hM fun A hA => (h A hA).trans hε) (pr_few_fresh_le f hk)) le_rfl ?_
  calc _ = 1 / (2 * S) + margin n m S / 2 ^ k * (1 / (2 * S) : ℝ) := by
        rw [← Nat.cast_mul, ← height]
        simp only [glError, margin, accuracy]
        push_cast
        field_simp
        ring
    _ ≤ 1 / (2 * S) + 1 * (1 / (2 * S)) := by
        gcongr
        exact div_le_one_of_le₀ (by exact_mod_cast lower) (by positivity)
    _ = 1 / S := by ring

end Cryptography
