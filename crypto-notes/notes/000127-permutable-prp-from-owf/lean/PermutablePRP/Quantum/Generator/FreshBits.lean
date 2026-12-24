import PermutablePRP.Quantum.Generator.GoldreichLevin
import Shared.Cryptography.OneWay.NextBits

/-!
# More unpredictable bits than coins

`Hill.stream f` lists `n` random inner products with `f x` and then `2 n + 1` with `x`. At the positions that are called `Fresh`,
of which there are more than `n`, the earlier bits do not reveal the string. So the bit there looks fresh to the test.
-/

noncomputable section
namespace PermutablePRP.BlackBox
open Complexity Cryptography Finset Hill

variable {Y : Type} [Bits Y] {D : Y → Law F2} {n m k s S M : ℕ} {f : Str n → Str m} {ε δ : ℝ}

/-- No algorithm of size `t` that consults `D` inverts `f` with probability above `ε`. -/
def Withstands (f : Str n → Str m) (D : Y → Law F2) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Law (Str m → Str n), Consults D A t → (A.ex fun A => (unif (Str n)).pr fun x => f (A (f x)) = f x) ≤ ε

theorem Withstands.mono (h : Withstands f D S ε) (le : ε ≤ δ) : Withstands f D S δ := fun A small => (h A small).trans le

/-- One can always guess a preimage. -/
theorem Withstands.guess (h : Withstands f D S ε) : 1 / 2 ^ n ≤ ε :=
  le_trans (by simp [mass_unif]) ((Law.mass_le_pr (unif (Str n)) (E := fun x => f 0 = f x) rfl).trans (h _ (.const 0)))

/-- Few inner products do not determine a value of `f` that has few preimages. -/
theorem pr_finds_value_le {i : Fin (3 * n + 1)} (early : i.val < n) (R : Rows n m) (A : Str (3 * n + 1) → Fin m ⊕ Fin n → F2) :
    ((unif (Str n)).pr fun x => Fresh f k i x ∧ A (entriesBefore i (Hill.stream f (R, x))) = hashed f i x) ≤ 1 / 2 ^ k := by
  refine (pr_entriesBefore_le _ i (fun x t => Fresh f k i x ∧ A t = hashed f i x) (ε := 1 / 2 ^ (i.val + k))
    fun t => ?_).trans_eq (by rw [pow_add]; field_simp)
  refine (Law.pr_mono _ fun x h => ?_).trans (pr_value_le f _ fun j => A t (.inl j))
  exact ⟨by have := h.1; omega, by simp [h.2, hashed, early]⟩

/-- To find `x` from `f x` and few inner products with `x` would be to invert `f`, since these can be guessed. -/
theorem Withstands.pr_finds_input_le (hf : Withstands f D (S + (3 * n + 1) * (m + n)) (1 / (2 ^ k) ^ 2))
    {i : Fin (3 * n + 1)} (late : ¬i.val < n) (R : Rows n m) {A : Law (Str (3 * n + 1) → Fin m ⊕ Fin n → F2)}
    (hA : Consults D A S) :
    (A.ex fun A => (unif (Str n)).pr fun x => Fresh f k i x ∧ A (entriesBefore i (Hill.stream f (R, x))) = hashed f i x) ≤
      1 / 2 ^ k := by
  let fill (t : Str (3 * n + 1)) (v : Str m) : Str (3 * n + 1) := fun p => if p.val < n then R p ⬝ᵥ Sum.elim v fun _ => 0 else t p
  have small (t : Str (3 * n + 1)) : HasCirc (fill t) ((3 * n + 1) * (m + n)) := by
    refine (HasCirc.pi_const (s := m + n) fun p => ?_).mono (by simp)
    simp only [fill]
    split_ifs
    · exact (hasCirc_const_dotProduct _ (by fun_prop)).mono (by simp)
    · exact (IsProj.const _).hasCirc
  let Finds (ω : (Str (3 * n + 1) → Fin m ⊕ Fin n → F2) × Str n) (t : Str (3 * n + 1)) : Prop :=
    (2 ^ (i.val - n) / 2 ^ k : ℝ) ≤ preimages f ω.2 ∧ (fun j => ω.1 (fill t (f ω.2)) (.inr j)) = ω.2
  have each (t : Str (3 * n + 1)) : (A.prod (unif _)).pr (Finds · t) ≤ 1 / (2 ^ k) ^ 2 / (2 ^ (i.val - n) / 2 ^ k) := by
    rw [le_div_iff₀ (by positivity), Law.pr_prod, ← Law.ex_mul_const]
    exact (A.ex_mono fun A => pr_finds_input_mul_le f (fun v j => A (fill t v) (.inr j)) _).trans
      (hf _ (hA.comp (after := fun z j => z (.inr j)) (small t) (by fun_prop)))
  refine ((A.prod (unif _)).pr_mono
    (E := fun ω => Fresh f k i ω.2 ∧ ω.1 (entriesBefore i (Hill.stream f (R, ω.2))) = hashed f i ω.2) ?_).trans
    ((pr_revealed_le (fun ω => Hill.stream f (R, ω.2)) n i Finds each).trans_eq (by field_simp))
  rintro ⟨A, x⟩ ⟨fresh, finds⟩
  dsimp only [Finds] at fresh finds ⊢
  constructor
  · have many : 2 ^ (i.val - n) ≤ preimages f x * 2 ^ k :=
      calc _ ≤ 2 ^ (Nat.log 2 (preimages f x) + k) := Nat.pow_le_pow_right two_pos (by omega)
        _ ≤ _ := (pow_add ..).trans_le (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (preimages_pos f x).ne'))
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast many
  · have same : fill (fun p => if n ≤ p.val ∧ p.val < i then Hill.stream f (R, x) p else 0) (f x) =
        entriesBefore i (Hill.stream f (R, x)) := by
      funext p
      simp only [fill, entriesBefore, Hill.stream, hashed]
      split_ifs <;> first | rfl | omega
    simp only [same, finds, hashed, ite_eq_right late, Sum.elim_inr]

/-- Where a position is fresh, its bit may be replaced by a uniform one, given the public vectors and the earlier bits. -/
theorem Withstands.fools_stream (hf : Withstands f D (s + glSize (m + n) 0 M + (3 * n + 1) * (m + n)) (1 / (2 ^ k) ^ 2))
    (hM : 0 < M) (i : Fin (3 * n + 1)) :
    Fools (accepts D) s (glError (m + n) M (1 / 2 ^ k))
      (law fun w : Rows n m × Str n => ((w.1, entriesBefore i (Hill.stream f w)), Hill.stream f w i))
      ((unif (Rows n m × Str n)).bind fun w => law fun u : F2 =>
        ((w.1, entriesBefore i (Hill.stream f w)), if Fresh f k i w.2 then u else Hill.stream f w i)) := by
  have size : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  rw [law_prod, unif_prod, ← size]
  refine fools_next_dotProduct (μ := unif (Str n)) (x := hashed f) (good := Fresh f k i) i hM fun R A hA => ?_
  by_cases early : i.val < n
  · exact A.ex_le_const (pr_finds_value_le early R)
  · exact hf.pr_finds_input_le early R (size ▸ hA)

end PermutablePRP.BlackBox
