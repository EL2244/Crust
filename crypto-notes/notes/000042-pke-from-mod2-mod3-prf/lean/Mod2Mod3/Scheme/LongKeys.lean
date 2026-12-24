import Mod2Mod3.Scheme.MatrixAndFunction
import Mod2Mod3.Scheme.Pads
import Mod2Mod3.Scheme.SumOfProducts
import Mod2Mod3.Scheme.XorOfCopies

/-! # From examples to encryption

A layered function of n input bits is a sum of products with pointers of n^s₀ bits. The scheme can use it for tables with any
number N of coordinates that is polynomially larger than n^s₀. If the function withstands circuits of size 2^(n^s), then in
terms of N it has almost the level N^(s/s₀), and this is more than the scheme's running time 2^O(N). -/

namespace Mod2Mod3
open Pke Filter Function Pke.WeakPrfs.Lin
open BlockCiphers.Standard (PKE)

/-- Some sum of 2^b products of K lookups has error at least 1/l against circuits of size 2^L. -/
def HardSumOfProducts (K b l L : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (p : ℕ) (F : Ω → V p → F2),
    0 < l ∧ SumOfProducts F K b ∧ MildlyUnpredictable F uniformInputs (2 ^ L) (1 / l)

/-- Short sums of products that are mildly unpredictable give the first two hypotheses of the general construction. -/
theorem pads_and_shallow {K b l L : ℕ → ℕ} {α γ δ e : ℝ} (few : UpExp K (1 / 11)) (b_upper : UpExp b α)
    (b_lower : LowExp b α) (mild : UpExp l e) (level : LowExp L δ) (α_pos : 0 < α) (α_lt : α < 1) (one_lt : 1 < γ)
    (γ_lt : γ < δ) (hard : ∀ᶠ N : ℕ in atTop, HardSumOfProducts (K N) (b N) (l N) (L N)) :
    PadsExist γ ∧ ShallowFunctionsExist γ := by
  suffices both : ∀ᶠ N : ℕ in atTop, LookupMatrix N (K N) (b N + b N + (b N + b N)) (⌊(N : ℝ) ^ γ⌋₊ + N) ∧
      HasWeakPrf N ((b N + b N) * 9) (Nat.clog 2 (K N) + 4) (⌊(N : ℝ) ^ γ⌋₊ + N) from
    have twice := b_upper.add b_upper
    ⟨padsExist_of_lookupMatrices few (twice.add twice) α_lt (both.mono fun _ h => h.1),
      _, _, α + 0, by linarith, twice.mul (.const 9), few.clog.add_const le_rfl 4,
      both.mono fun _ h => h.2.mono (Nat.le_add_right ..)⟩
  obtain ⟨c, xorLemma⟩ := pseudorandomValues_xorOfCopies
  have Λ_upper : UpExp (fun N => ⌊(N : ℝ) ^ γ⌋₊ + N + 8 * N) γ :=
    ((upExp_floor_rpow (by linarith)).add (UpExp.id.mono one_lt.le)).add ((UpExp.id.const_mul 8).mono one_lt.le)
  filter_upwards [hard, b_lower.eventually_pos, (b_upper.add b_upper).eventually_le LowExp.id α_lt,
    few.eventually_le_two_pow (b_lower.add_right b) α_pos, (mild.mul (Λ_upper.const_mul c)).eventually_le_two_pow b_lower α_pos,
    (Λ_upper.const_mul c).eventually_le level γ_lt]
    with N ⟨Ω, _, _, p, F, l_pos, form, hard⟩ b_pos short factors copies enough
  have random := xorLemma l_pos (by omega) copies (Nat.pow_le_pow_right two_pos (by omega))
    (hard.mono (Nat.pow_le_pow_right two_pos enough) le_rfl)
  exact ⟨form.xorOfCopies.lookupMatrix random factors short (by omega),
    form.xorOfCopies.hasWeakPrf random factors short (by omega)⟩

/-- Some layered function, with at most n input bits and n^c key bits, is mildly unpredictable from uniform inputs. -/
def HardLayeredFunction (r c q : ℕ) (s : ℝ) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ℕ) (F : (ι → F2) → V p → F2) (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω)
    (key : Ω → ι → F2), Fintype.card ι ≤ n ^ c ∧ p ≤ n ∧ InClass (uncurry F) r c n ∧
      MildlyUnpredictable (fun ω => F (key ω)) uniformInputs (sizeBound s n) (1 / n ^ q)

/-- **Proposition 11.10, long keys.** Such functions and circular security give public-key encryption. -/
theorem long_keys (r c : ℕ) : ∃ s₀ : ℝ, 11 / 12 ≤ s₀ ∧ s₀ < 1 ∧ ∀ {s γ β : ℝ} {q : ℕ}, s₀ < s → 1 < γ → β < s / s₀ → β < γ →
    (∀ᶠ n : ℕ in atTop, HardLayeredFunction r c q s n) → CircularSecurity γ → PKE β := by
  obtain ⟨s₀, s₀_ge, s₀_lt, sums⟩ := sumOfProducts_of_layered r c
  refine ⟨s₀, s₀_ge, s₀_lt, fun {s γ β q} s_gt one_lt β_lt β_lt_γ hard hints => ?_⟩
  have s₀_pos : 0 < s₀ := by linarith
  have s_pos : 0 < s := by linarith
  -- We aim at the level N^γ'.
  obtain ⟨γ', above, below⟩ :=
    exists_between (max_lt (lt_min β_lt β_lt_γ) (lt_min ((lt_div_iff₀ s₀_pos).2 ((one_mul s₀).trans_lt s_gt)) one_lt))
  rw [max_lt_iff] at above
  rw [lt_min_iff, lt_div_iff₀ s₀_pos] at below
  -- At the length n = N^θ the pointers are shorter than N, and the function has a level above N^γ'.
  obtain ⟨θ, secure, short⟩ := exists_between (show γ' / s < 1 / s₀ by rw [div_lt_div_iff₀ s_pos s₀_pos]; linarith [below.1])
  have θ_pos : 0 < θ := (div_pos (one_pos.trans above.2) s_pos).trans secure
  rw [div_lt_iff₀' s_pos] at secure
  rw [lt_div_iff₀ s₀_pos, mul_comm] at short
  have n_upper := upExp_floor_rpow θ_pos.le
  have n_lower := lowExp_floor_rpow θ_pos.le
  have few := ((upExp_ceil_rpow (β := 1 / 12) (by norm_num)).comp n_upper (by norm_num) θ_pos.le).mono
    (show 1 / 12 * θ ≤ 1 / 11 by linarith [mul_le_mul_of_nonneg_right s₀_ge θ_pos.le])
  have sums : ∀ᶠ n : ℕ in atTop, HardSumOfProducts ⌈(n : ℝ) ^ (1 / 12 : ℝ)⌉₊ ⌊(n : ℝ) ^ s₀⌋₊ (n ^ q) ⌊(n : ℝ) ^ s⌋₊ := by
    filter_upwards [sums, hard, eventually_gt_atTop 0]
      with n sums ⟨ι, _, p, F, Ω, _, _, key, keyLength, inputLength, layered, hard⟩ n_pos
    exact ⟨Ω, ‹_›, ‹_›, p, _, Nat.pow_pos n_pos, (sums keyLength inputLength layered).comp_key key,
      hard.mono le_rfl (by simp)⟩
  obtain ⟨pads, shallow⟩ := pads_and_shallow few ((upExp_floor_rpow s₀_pos.le).comp n_upper s₀_pos.le θ_pos.le)
    ((lowExp_floor_rpow s₀_pos.le).comp n_lower s₀_pos θ_pos) (n_upper.pow q)
    ((lowExp_floor_rpow s_pos.le).comp n_lower s_pos θ_pos) (mul_pos s₀_pos θ_pos) short above.2 secure
    ((n_lower.tendsto θ_pos).eventually sums)
  exact general_construction above.2 above.1 pads shallow (hints.mono below.2.le)

end Mod2Mod3
