import ConcreteGap.Parameters.Large

/-!
# The large parameters as functions of the size

The three numbers of `Large.lean` are chosen from the size `n`, in polynomial time. The rows are as long as the budget allows.
-/

noncomputable section
namespace ConcreteGap.Large
open Complexity Circuit Layout Parameters

/-- The size from which the formulas are used. -/
@[irreducible] def threshold : ℕ := 2 ^ 3 ^ 9

theorem threshold_eq {k : ℕ} (hk : 3 ^ 9 = k) : threshold = 2 ^ k := by subst hk; decide +kernel

variable (code : BaseCode) (n : ℕ)

/-- The least `h` for which `3 ^ h` exceeds `log n`. -/
def level : ℕ := Nat.log 3 (Nat.log 2 n) + 1

/-- What it costs to add one block to every row. -/
def price (h : ℕ) : ℕ := 2 ^ 100 * 2 ^ bits h * 2 ^ bits h * (code.blockLength + 2 * code.gates + 73)

/-- The parameters at the size `n`. -/
abbrev atSize : Parameters := parameters code (level n) (Nat.log 3 n + 2) (n / price code (level n))

variable {code n}

theorem level_spec (large : threshold ≤ n) :
    10 ≤ level n ∧ 6 * bits (level n) + 1000 ≤ Nat.log 2 n ∧ 2 ^ Nat.log 2 n ≤ n := by
  obtain ⟨k, hk, large⟩ : ∃ k, 3 ^ 9 = k ∧ 2 ^ k ≤ n := ⟨_, rfl, (threshold_eq rfl).ge.trans large⟩
  have digits := hk.trans_le (Nat.le_log_of_pow_le one_lt_two large)
  have ten : 10 ≤ level n := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) digits)
  have : 3 ^ level n ≤ Nat.log 2 n * 3 := Nat.mul_le_mul_right 3 (Nat.pow_log_le_self 3 (by omega))
  have pos := (Nat.two_pow_pos _).trans_le large
  exact ⟨ten, by have := bits_le ten; omega, Nat.pow_log_le_self 2 pos.ne'⟩

theorem balanced (modest : code.blockLength + 2 * code.gates + 73 ≤ 2 ^ 20) (large : threshold ≤ n) :
    Balanced (level n) (Nat.log 3 n + 2) (n / price code (level n)) := by
  obtain ⟨ten, room, below⟩ := level_spec large
  have above := Nat.lt_pow_succ_log_self one_lt_two n
  have pos := (Nat.two_pow_pos _).trans_le below
  have := Nat.pow_log_le_self 3 pos.ne'
  have := Nat.lt_pow_succ_log_self (b := 3) (by decide) n
  have long {k} (hk : k ≤ Nat.log 2 n / 2 + 10) : 2 ^ k ≤ n / price code (level n) := by
    refine (Nat.le_div_iff_mul_le (by unfold price; positivity)).2 (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ modest))
      (le_trans ?_ below))
    simp only [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have := degrees (Nat.log 3 n)
  have := Nat.pow_add 2 (Nat.log 2 n) 5
  simp only [Nat.succ_eq_add_one] at *
  refine ⟨ten, ⟨long (by omega), long ?_⟩, ?_, ?_⟩
  · have : Nat.log 2 (3 ^ (Nat.log 3 n + 2)) < Nat.log 2 n + 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
    change Nat.log 2 (3 ^ (Nat.log 3 n + 2)) / 2 + 1 ≤ _; omega
  · refine le_trans (Nat.mul_le_mul_right _ ?_) ((Nat.mul_div_le n (price code (level n))).trans (by omega))
    exact le_of_eq_of_le (by ring) (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_two_pow (n := bits (level n))))
      (show 8 ≤ _ by omega))
  · have : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ 3 ^ level n := Nat.pow_le_pow_right two_pos (Nat.lt_pow_succ_log_self (by decide) _)
    omega

theorem printed_cyclotomic {d : ℕ → ℕ} (hd : PTime enc d) : PrintedModulus enc fun n => .cyclotomic (d n) := by
  constructor <;> dsimp only [Modulus.cyclotomic] <;> ptime

theorem ptime_three_pow_log {f : ℕ → ℕ} (hf : PTime enc f) (k : ℕ) : PTime enc fun n => 3 ^ (Nat.log 3 (f n) + k) := by
  have : PTime enc fun n => 3 ^ Nat.log 3 (f n) := (PTime.const 3).powNat (by ptime) (hf.succ.pbound.of_le fun n => by
    rcases eq_or_ne (f n) 0 with h | h
    exacts [by simp [h], (Nat.pow_log_le_self 3 h).trans (Nat.le_succ _)])
  simp only [pow_add]; ptime

/-- The family for large sizes. -/
def family (modest : code.blockLength + 2 * code.gates + 73 ≤ 2 ^ 20) (short : code.r ≤ 100) : Family :=
  have power := ptime_three_pow_log (f := fun n => Nat.log 2 (max n threshold)) (by ptime)
  { p n := atSize code (max n threshold)
    S := parameters code 0 0 0
    -- Each side is compared with the common value. A kernel that compares the two sides may compare all their numbers.
    K_eq _ := .trans (b := 48) rfl rfl
    word_eq _ := .trans (b := towerWord 6) rfl rfl
    label_eq _ := .trans (b := towerLabel) rfl rfl
    code_eq _ := .trans (b := code) rfl rfl
    θ_eq _ _ := .trans (b := 2) rfl rfl
    κ_eq _ _ := .trans (b := 0) rfl rfl
    fixed_masks _ many := (many rfl).elim
    numbers := by
      have hbits : PTime enc fun n => bits (level (max n threshold)) := by unfold bits level; ptime
      have : PTime enc fun n => 2 ^ bits (level (max n threshold)) :=
        (PTime.const 2).powNat hbits ((PTime.self.maxNat (.const threshold)).pbound.of_le fun n =>
          have ⟨_, room, below⟩ := level_spec (le_max_right n threshold)
          (Nat.pow_le_pow_right two_pos (by omega)).trans below)
      dsimp only [atSize, parameters, tower, price]; ptime
    μ _ := PTime.const 1
    maskField _ := printed_cyclotomic (power 1)
    hash _ := ⟨printed_cyclotomic (power 3), printed_cyclotomic (power 2), PTime.const 2, (PTime.const 2).mulNat (power 1),
      ptime_three_pow_log (PTime.self.maxNat (.const threshold)) 2⟩
    valid _ := valid
    wired := wired
    rows_fit n := ⟨short.trans (show 100 ≤ bits _ by unfold bits; omega),
      (Nat.two_pow_pos _).trans_le (balanced modest (le_max_right n _)).long_rows.1⟩
    masks_fit n j _ := (balanced modest (le_max_right n _)).masksFit j
    hash_fits n j _ := (balanced modest (le_max_right n _)).hashFits j }

/-- The criterion for large sizes, where hardly any entropy is needed. -/
def criterion (c S : ℚ) (hints : Criterion.Hints) : Criterion :=
  { c, Λ := 1e-12, S, ε := 1e-8, K := 48, δ := fun _ => 1e-9, E := fun _ => 1e-7, hints }

/-- **The gap at all large sizes.** -/
theorem gapOn {e : ℕ} {c Λ S ρ : ℚ} {hints : Criterion.Hints} (good : code.IsGood e 0) (cuts : RandomCuts c Λ)
    (checked : (code.blockLength + 2 * code.gates + 73 ≤ 2 ^ 20 ∧ code.r ≤ 100 ∧ code.sums.length = 0) ∧ Λ ≤ 2 ^ 100 ∧ 0 ≤ ρ ∧
      ρ * (code.blockLength + 2 * code.gates + 74) ≤ S * code.blockLength ∧ (criterion c S hints).Holds) :
    GapOn (atSize code) ρ (threshold ≤ ·) := by
  obtain ⟨⟨modest, short, sums⟩, variance, ρ0, gap, holds⟩ := checked
  have same (n) (large : threshold ≤ n) : (family modest short).p n = atSize code n :=
    congrArg (atSize code) (max_eq_left large)
  refine ((family modest short).gapOn holds cuts fun n large => ?_).congr same
  rw [same n large, atSize]
  have b := balanced modest large
  have under := Nat.div_mul_le_self n (price code (level n))
  have beyond := (Nat.lt_mul_div_succ n (show 0 < price code (level n) by unfold price; positivity)).le
  generalize n / price code (level n) = lam, Nat.log 3 n + 2 = logC at *
  generalize level n = h at *
  have tiles : 2 ^ 100 ≤ 2 ^ bits h := Nat.pow_le_pow_right two_pos (by unfold bits; omega)
  have rows := b.long_rows.1
  have length : (parameters code h logC lam).q = 2 ^ 100 * 2 ^ bits h * 2 ^ bits h * (lam * code.blockLength) := rfl
  have long : 2 ^ 100 * 2 ^ bits h ≤ (parameters code h logC lam).q :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (show 0 < lam by omega) (Nat.succ_pos _)))
  refine ⟨⟨⟨rfl, fun _ => excludedShare_le⟩, b.needs good short, ?_, ?_⟩, (b.size_le sums).trans under, ?_⟩
  · have : ((2 ^ 200 : ℕ) : ℚ) ≤ (parameters code h logC lam).q := Nat.cast_le.2 (by omega)
    exact_mod_cast (show Λ ≤ (criterion c S hints).Λ * (parameters code h logC lam).q by
      push_cast at this; dsimp only [criterion]; linarith)
  · have := b.seed_le (code := code) 0
    have := le_tiles h
    have := (Nat.cast_le (α := ℝ)).2
      (show 10 ^ 8 * ((parameters code h logC lam).seedLength 0 + 100) ≤ (parameters code h logC lam).q by omega)
    dsimp only [criterion]; push_cast at this ⊢; linarith
  · have rounding : n ≤ 2 ^ 100 * 2 ^ bits h * 2 ^ bits h * lam * (code.blockLength + 2 * code.gates + 74) := by
      rw [price] at beyond
      linarith [Nat.mul_le_mul_left (2 ^ bits h * 2 ^ bits h) (show code.blockLength + 2 * code.gates + 73 ≤ lam by omega)]
    have := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℚ)).2 rounding) ρ0
    exact_mod_cast (show ρ * n ≤ (criterion c S hints).S * (parameters code h logC lam).q by
      rw [length]; dsimp only [criterion]; push_cast at this ⊢
      linarith [mul_le_mul_of_nonneg_left gap (by positivity : (0 : ℚ) ≤ 2 ^ bits h * 2 ^ bits h * lam)])

end ConcreteGap.Large
