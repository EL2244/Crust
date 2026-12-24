import SearchToDecision.Invariants.Setting
import SearchToDecision.Codes.LowWeight
import SearchToDecision.Solvers.Basic

/-!
# Working with large settings and hard settings

The error terms that the paper calls `η` are below every inverse power of `N`. A setting without a weak solver still has none
after the size parameter is multiplied by a polynomial, or the codes are made longer by a constant.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Matrix hiding one_div_pow
open Fintype (card)

/-- At a rate of at most `1 - 1/A`, the redundancy `j` is at least `N/A`. -/
theorem exists_redundancy {A k N : ℕ} (pos : 0 < N) (rate : A * k + N ≤ A * N) : ∃ j, N = k + j ∧ N ≤ A * j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_of_mul_lt_mul_left (by omega : A * k < A * N)).le
  exact ⟨j, rfl, by linarith⟩

namespace Setting
variable {F : Type} [Bits F] {X : Setting F} {A c c' : ℕ}

theorem one_le_length (X : Setting F) : (1 : ℝ) ≤ X.N := Nat.one_le_cast.2 Fintype.card_pos

theorem IsLarge.mono (hX : X.IsLarge A c') (le : c ≤ c') : X.IsLarge A c :=
  { hX with length_ge := le.trans hX.length_ge, width_ge := (Nat.mul_le_mul_right _ le).trans hX.width_ge }

theorem IsLarge.resize (hX : X.IsLarge A c) {s : ℝ} (one_le : 1 ≤ s) : IsLarge { X with s } A c :=
  ⟨hX.rate_ge, hX.rate_le, hX.length_ge, hX.width_ge, one_le⟩

theorem IsLarge.redundancy (hX : X.IsLarge A c) : ∃ j, X.N = X.k + j ∧ X.N ≤ A * j :=
  exists_redundancy Fintype.card_pos hX.rate_le

theorem HasWeakSolver.mono [Field F] [Fintype F] (solver : X.HasWeakSolver c) (hs : 1 ≤ X.s) (le : c ≤ c') :
    X.HasWeakSolver c' := by
  obtain ⟨y, few, finds⟩ := solver
  have one_le := X.one_le_length
  exact ⟨y, few.trans le, finds.mono (by gcongr) (by gcongr) le_rfl⟩

end Setting

variable (F : Type) [Bits F] (A : ℕ)

/-! ## Large settings -/

variable {F A} in
theorem eventually_large_iff {P : Setting F → Prop} : (∀ᶠ X in large F A, P X) ↔ ∃ c, ∀ X : Setting F, X.IsLarge A c → P X := by
  have nested : Antitone fun c => {X : Setting F | X.IsLarge A c} := fun _ _ le _ hX => Setting.IsLarge.mono hX le
  simp [large, (HasAntitoneBasis.iInf_principal nested).eventually_iff]

theorem large_isLarge (c : ℕ) : ∀ᶠ X in large F A, X.IsLarge A c := eventually_large_iff.2 ⟨c, fun _ => id⟩

/-- What holds for all large numbers holds for the length. -/
theorem large_length {P : ℕ → Prop} (hP : ∀ᶠ N in atTop, P N) : ∀ᶠ X in large F A, P X.N :=
  let ⟨c, holds⟩ := eventually_atTop.1 hP
  (large_isLarge F A c).mono fun _ hX => holds _ hX.length_ge

theorem large_le_length (c : ℝ) : ∀ᶠ X in large F A, c ≤ X.N :=
  (large_isLarge F A ⌈c⌉₊).mono fun _ hX => Nat.ceil_le.1 hX.length_ge

theorem large_one_le_s : ∀ᶠ X in large F A, 1 ≤ X.s := (large_isLarge F A 0).mono fun _ hX => hX.one_le_s

/-- The dimension and the redundancy exceed every constant. -/
theorem large_dimension (c : ℕ) : ∀ᶠ X in large F A, c ≤ X.k ∧ X.k + c ≤ X.N := by
  filter_upwards [large_isLarge F A (A * c + 1)] with X hX
  obtain ⟨j, sum, redundant⟩ := hX.redundancy
  have := Nat.lt_of_mul_lt_mul_left (hX.length_ge.trans hX.rate_ge)
  have := Nat.lt_of_mul_lt_mul_left (hX.length_ge.trans redundant)
  omega

theorem large_fits (c : ℕ) : ∀ᶠ X in large F A, ∀ (τ : Type) [Fintype τ], card τ ≤ X.k + X.N + c → X.Fits τ := by
  filter_upwards [large_isLarge F A 2, large_dimension F A c] with X hX dimension τ _ small
  have := hX.width_ge
  have := Nat.le_self_pow two_ne_zero X.N
  exact ⟨by omega⟩

/-- What is exponentially small is below every inverse power. -/
theorem large_exponentially_small (b : ℕ) (C : ℝ) (a : ℕ) :
    ∀ᶠ X in large F A, ∀ x : ℝ, 0 ≤ x → x ^ (b + 1) ≤ 1 / 2 ^ X.N → C * x ≤ 1 / X.N ^ a := by
  have limit := (tendsto_pow_const_div_const_pow_of_one_lt ((a + 1) * (b + 1)) one_lt_two).eventually (gt_mem_nhds one_pos)
  filter_upwards [large_length F A limit, large_le_length F A C] with X limit long x nonneg small
  have power : ((X.N : ℝ) ^ (a + 1) * x) ^ (b + 1) ≤ 1 := by grw [mul_pow, ← pow_mul, small, mul_one_div, limit]
  rw [le_div_iff₀ (by positivity)]
  calc C * x * X.N ^ a ≤ X.N * x * X.N ^ a := by gcongr
    _ = X.N ^ (a + 1) * x := by ring
    _ ≤ 1 := (pow_le_one_iff_of_nonneg (by positivity) b.succ_ne_zero).1 power

variable [Field F] [Fintype F]

omit [Bits F] in
variable {A} in
theorem two_pow_le_card_pow {N j : ℕ} (le : N ≤ A * j) : (2 : ℝ) ^ N ≤ ((card F : ℝ) ^ j) ^ (A + 1) := by
  have two_le : (2 : ℝ) ≤ card F := mod_cast Fintype.one_lt_card (α := F)
  grw [← pow_mul, ← two_le]
  exact pow_le_pow_right₀ one_le_two (by linarith)

/-- The probability that a few columns are dependent, or that the rows are, is negligible. -/
theorem large_negligible (C : ℝ) (a : ℕ) : ∀ᶠ X in large F A,
    C / (card F : ℝ) ^ X.k ≤ 1 / X.N ^ a ∧ C * (card F : ℝ) ^ X.k / (card F : ℝ) ^ X.N ≤ 1 / X.N ^ a := by
  filter_upwards [large_isLarge F A 0, large_exponentially_small F A A C a] with X hX small
  have negligible {j : ℕ} (le : X.N ≤ A * j) : C / (card F : ℝ) ^ j ≤ 1 / X.N ^ a := by
    rw [← mul_one_div]
    exact small _ (by positivity) (by grw [one_div_pow, two_pow_le_card_pow F le])
  obtain ⟨j, sum, redundant⟩ := hX.redundancy
  exact ⟨negligible hX.rate_ge, le_trans (le_of_eq (by rw [sum, pow_add]; field_simp)) (negligible redundant)⟩

/-- For a large constant `g`, the vectors of low weight are few, and a random code contains none. -/
theorem large_lowWeight [DecidableEq F] : ∃ g > 0, ∀ a : ℕ, ∀ᶠ X in large F A,
    (lowWeightCount F X.Col g : ℝ) ^ 2 / (card F : ℝ) ^ X.k ≤ 1 / X.N ^ a ∧
      ℙ[Y : X.Mat, ∃ u ≠ 0, LowWeight g (u ᵥ* Y)] ≤ 1 / X.N ^ a := by
  obtain ⟨g, g_pos, few⟩ := ((eventually_gt_atTop 0).and (lowWeightCount_pow_le F (4 * (A + 1)))).exists
  refine ⟨g, g_pos, fun a => ?_⟩
  filter_upwards [large_isLarge F A 0, large_exponentially_small F A (2 * A + 1) 1 a] with X hX small
  have count : (lowWeightCount F X.Col g : ℝ) ^ (4 * (A + 1)) ≤ 2 ^ X.N := by exact_mod_cast few X.Col
  have negligible {j : ℕ} (le : X.N ≤ A * j) : (lowWeightCount F X.Col g : ℝ) ^ 2 / (card F : ℝ) ^ j ≤ 1 / X.N ^ a := by
    refine (one_mul _).ge.trans (small _ (by positivity) ?_)
    calc _ = (lowWeightCount F X.Col g : ℝ) ^ (4 * (A + 1)) / (((card F : ℝ) ^ j) ^ (A + 1)) ^ 2 := by ring
      _ ≤ 2 ^ X.N / (2 ^ X.N) ^ 2 := by gcongr ?_ / ?_ ^ 2; exact two_pow_le_card_pow F le
      _ = 1 / 2 ^ X.N := by field_simp
  obtain ⟨j, sum, redundant⟩ := hX.redundancy
  refine ⟨negligible hX.rate_ge, (pr_lowWeight_word_le g).trans (le_trans ?_ (negligible redundant))⟩
  rw [show card X.Col = card X.Row + j from sum, pow_add]
  calc _ = (lowWeightCount F X.Col g : ℝ) / (card F : ℝ) ^ j := by field_simp
    _ ≤ _ := by gcongr; exact_mod_cast Nat.le_self_pow two_ne_zero _

/-! ## Hard settings -/

variable {F A} in
/-- What "for all hard settings" means: there is a constant such that every large setting has a weak solver or the property. -/
theorem eventually_hard_iff {P : Setting F → Prop} :
    (∀ᶠ X in hard F A, P X) ↔ ∃ c, ∀ X : Setting F, X.IsLarge A c → ¬X.HasWeakSolver c → P X := by
  have nested : Antitone fun c => {X : Setting F | X.IsLarge A c ∧ ¬X.HasWeakSolver c} := fun _ _ le _ hX =>
    ⟨hX.1.mono le, fun solver => hX.2 (solver.mono hX.1.one_le_s le)⟩
  simp [hard, (HasAntitoneBasis.iInf_principal nested).eventually_iff]

theorem hard_le_large : hard F A ≤ large F A := iInf_mono fun _ => principal_mono.2 fun _ hX => hX.1

/-- In a hard setting, no circuit with polynomial overhead finds the permutation for one code in eight. -/
theorem hard_not_finds (c : ℕ) : ∀ᶠ X in hard F A, ¬X.Finds X.Row X.Col (X.N ^ c * X.s) (1 / X.N ^ c) (1 / 8) :=
  eventually_hard_iff.2 ⟨c, fun _ _ none finds => none ⟨0, c.zero_le, finds.reindex (by simp) (by simp)⟩⟩

variable {F A} {P : Setting F → Prop}

theorem of_large (hP : ∀ᶠ X in large F A, P X) : ∀ᶠ X in hard F A, P X := hard_le_large F A hP

/-- The size parameter may grow by a polynomial factor. -/
theorem hard_resize (hP : ∀ᶠ X in hard F A, P X) (a : ℕ) :
    ∀ᶠ X in hard F A, ∀ s : ℝ, 1 ≤ s → s ≤ X.N ^ a * X.s → P { X with s } := by
  obtain ⟨c, holds⟩ := eventually_hard_iff.1 hP
  refine eventually_hard_iff.2 ⟨c + a, fun X hX none s s_ge s_le => ?_⟩
  have one_le := X.one_le_length
  have cost : X.N ^ c * s ≤ X.N ^ (c + a) * X.s := by rw [pow_add, mul_assoc]; gcongr
  have chance : 1 / (X.N : ℝ) ^ (c + a) ≤ 1 / X.N ^ c := by gcongr; omega
  exact holds _ ((hX.mono (Nat.le_add_right c a)).resize s_ge) fun ⟨y, few, finds⟩ =>
    none ⟨y, by omega, finds.mono cost chance le_rfl⟩

/-- The format may also grow, by `e` rows and `2e` columns. -/
theorem hard_extend (hP : ∀ᶠ X in hard F A, P X) (e a : ℕ) :
    ∀ᶠ X : Setting F in hard F A, ∀ (ρ ι : Type) [Fintype ρ] [Fintype ι] [DecidableEq ρ] [DecidableEq ι] [Nonempty ι]
      [X.Fits ρ] [X.Fits ι], card ρ = X.k + e → card ι = X.N + 2 * e →
        P { X.toMachine with Row := ρ, Col := ι, s := X.N ^ a * X.s } := by
  obtain ⟨c, holds⟩ := eventually_hard_iff.1 hP
  refine eventually_hard_iff.2 ⟨4 * c + a + 2 * e + 2, fun X hX none ρ ι _ _ _ _ _ _ _ rows columns => ?_⟩
  obtain ⟨rate_ge, rate_le, long, -, s_ge⟩ := id hX
  have two_le : 2 ≤ A := Nat.le_of_mul_le_mul_right (c := X.N) (by omega) (by omega)
  have added := Nat.mul_le_mul_right e two_le
  have one_le := X.one_le_length
  have power : (card ι : ℝ) ^ c ≤ X.N ^ (2 * c) := by
    rw [pow_mul]
    gcongr
    norm_cast
    nlinarith only [columns, long]
  have room : c * card ι ^ 2 ≤ X.width :=
    calc c * card ι ^ 2 ≤ c * (2 * X.N) ^ 2 := by gcongr; omega
      _ = 4 * c * X.N ^ 2 := by ring
      _ ≤ X.width := (hX.mono (by omega)).width_ge
  refine holds _ ⟨show card ι ≤ A * card ρ by rw [rows, columns]; linarith,
    show A * card ρ + card ι ≤ A * card ι by rw [rows, columns]; linarith, show c ≤ card ι by omega, room,
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le) s_ge⟩ fun ⟨y, few, finds⟩ => none ?_
  have cost : card ι ^ c * (X.N ^ a * X.s) ≤ X.N ^ (4 * c + a + 2 * e + 2) * X.s :=
    calc card ι ^ c * (X.N ^ a * X.s) ≤ X.N ^ (2 * c + a) * X.s := by rw [pow_add, mul_assoc]; gcongr
      _ ≤ _ := by gcongr _ ^ ?_ * _; omega
  have chance : 1 / (X.N : ℝ) ^ (4 * c + a + 2 * e + 2) ≤ 1 / card ι ^ c := by grw [power]; gcongr; omega
  exact ⟨e + y, by omega, (finds.mono cost chance le_rfl).reindex
    (by rw [Fintype.card_fin, Fintype.card_fin]; change card ρ + y = _; omega)
    (by rw [Fintype.card_fin, Fintype.card_fin]; change card ι + 2 * y = _; omega)⟩

end SearchToDecision
