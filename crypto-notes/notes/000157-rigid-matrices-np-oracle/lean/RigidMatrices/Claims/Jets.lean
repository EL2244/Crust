import RigidMatrices.Claims.Series

/-!
# The curve as a finite list of functions

Nothing is computed on the curve. The oracle is asked for a list of all functions of level at most `M`, each with the
first `M` terms of its power series and with its value. This list has polynomial length, so the laws below can be
checked one instance at a time. All that follows uses only these laws, and so it holds for whatever list the oracle
returns.
-/

noncomputable section

namespace RigidMatrices.Claims

open Finset PowerSeries

/-- A list of functions, each with a level, a power series and a value. Only the first `M` terms of a series matter. -/
structure FunctionList (K : Type) (M n : ℕ) (L : Type) where
  count : ℕ
  level : Fin count → Fin (M + 1)
  series : Fin count → Series K n
  value : Fin count → L

variable {K L : Type} [Field K] [Field L] {σ : CurveShape} {M n : ℕ}

/-- To the precision `μ`, the series `f` belongs to a function of level `j` with the value `y`. -/
def FunctionList.IsJet (J : FunctionList K M n L) (j μ : ℕ) (f : Series K n) (y : L) : Prop :=
  μ ≤ M ∧ ∃ i, (J.level i).val = j ∧ J.value i = y ∧ Agree μ (J.series i) f

/-- The laws of `CurveLaws`, up to the level and precision `M`. Here `unit` is a function with leading coefficient 1 and
value 0. -/
structure FunctionList.Lawful (σ : CurveShape) (J : FunctionList K M n L) (unit : Fin M → Fin n → K)
    (mix : Fin σ.merged → Fin σ.batch → Fin (σ.level + σ.slack) → Fin M → Fin n → K) : Prop where
  zero : ∀ j ≤ M, J.IsJet j M 0 0
  sub : ∀ i i', J.level i = J.level i' → J.IsJet (J.level i) M (J.series i - J.series i') (J.value i - J.value i')
  mul : ∀ i i', (J.level i).val + J.level i' ≤ M →
    J.IsJet ((J.level i).val + J.level i') M (J.series i * J.series i') (J.value i * J.value i')
  raise : ∀ i, (J.level i).val < M → J.IsJet ((J.level i).val + 1) M (X ^ 1 * J.series i) (J.value i)
  lower : ∀ i, 0 < (J.level i).val → coeff 0 (J.series i) = 0 →
    J.IsJet ((J.level i).val - 1) M (drop 1 (J.series i)) (J.value i)
  unique : ∀ i, (J.level i).val = 0 → coeff 0 (J.series i) = 0 → J.value i = 0
  injective : ∀ i, (J.level i).val = σ.degree → J.value i = 0 → ∀ k < M, coeff k (J.series i) = 0
  interpolate : ∀ α, ∃ i, (J.level i).val = σ.slack ∧ coeff 0 (J.series i) = α
  onto : ∀ y, ∃ i, (J.level i).val = σ.full ∧ J.value i = y
  unit_leading : coeff 0 (ofJet unit) = 1
  unit_value : ∀ j ≤ M, σ.full ≤ j → J.IsJet j M (ofJet unit) 0
  merge : ∀ x : Fin σ.batch → Fin (σ.level + σ.slack) → Fin n → K,
    (∀ l, ∃ y, J.IsJet σ.level (σ.level + σ.slack) (ofJet (x l)) y) ↔
      ∀ i, ∃ y, J.IsJet σ.mergedLevel (σ.mergedLevel + σ.steps * σ.full + σ.slack)
        (∑ l, ∑ k, C (x l k) * ofJet (mix i l k)) y

/-- A list of functions that obeys the laws. -/
structure Jets (K : Type) [Field K] (σ : CurveShape) (M n : ℕ) (L : Type) [Field L]
    extends list : FunctionList K M n L where
  unit : Fin M → Fin n → K
  mix : Fin σ.merged → Fin σ.batch → Fin (σ.level + σ.slack) → Fin M → Fin n → K
  laws : list.Lawful σ unit mix

/-- The same relation, for a list that obeys the laws. -/
def IsJet (J : Jets K σ M n L) : ℕ → ℕ → Series K n → L → Prop := J.list.IsJet

namespace IsJet

variable {J : Jets K σ M n L} {j j' μ μ' : ℕ} {f g : Series K n} {y z : L}

theorem level_le (h : IsJet J j μ f y) : j ≤ M := by
  obtain ⟨-, i, rfl, -⟩ := h
  exact Nat.le_of_lt_succ (J.level i).2

theorem congr (h : IsJet J j μ f y) (same : Agree μ f g) : IsJet J j μ g y :=
  ⟨h.1, h.2.imp fun _ h => ⟨h.1, h.2.1, fun k hk => (h.2.2 k hk).trans (same k hk)⟩⟩

theorem congr_iff (same : Agree μ f g) : IsJet J j μ f y ↔ IsJet J j μ g y :=
  ⟨(·.congr same), (·.congr fun k hk => (same k hk).symm)⟩

theorem mono (h : IsJet J j μ f y) (le : μ' ≤ μ) : IsJet J j μ' f y :=
  ⟨le.trans h.1, h.2.imp fun _ h => ⟨h.1, h.2.1, fun k hk => h.2.2 k (hk.trans_le le)⟩⟩

/-- Each member of the list is a jet to the full precision. -/
theorem entry (J : Jets K σ M n L) (i : Fin J.count) : IsJet J (J.level i) M (J.series i) (J.value i) :=
  ⟨le_rfl, i, rfl, rfl, fun _ _ => rfl⟩

/-- The series can be continued to the full precision. -/
theorem extend (h : IsJet J j μ f y) : ∃ g, IsJet J j M g y ∧ Agree μ g f := by
  obtain ⟨-, i, rfl, rfl, same⟩ := h
  exact ⟨_, entry J i, same⟩

theorem zero (hj : j ≤ M) (hμ : μ ≤ M) : IsJet J j μ 0 0 := IsJet.mono (J.laws.zero j hj) hμ

/-- The function `unit` has the value zero, at every level from `σ.full` on. -/
theorem unit (le : σ.full ≤ j) (hj : j ≤ M) (hμ : μ ≤ M) : IsJet J j μ (ofJet J.unit) 0 :=
  IsJet.mono (J.laws.unit_value j hj le) hμ

theorem sub (h : IsJet J j μ f y) (h' : IsJet J j μ g z) : IsJet J j μ (f - g) (y - z) := by
  obtain ⟨le, i, rfl, rfl, same⟩ := h
  obtain ⟨-, i', level, rfl, same'⟩ := h'
  exact (IsJet.mono (J.laws.sub i i' (Fin.ext level.symm)) le).congr fun k hk => by
    rw [map_sub, map_sub, same k hk, same' k hk]

theorem add (h : IsJet J j μ f y) (h' : IsJet J j μ g z) : IsJet J j μ (f + g) (y + z) := by
  simpa using h.sub ((zero h.level_le h.1).sub h')

theorem sum {ι : Type} {I : Finset ι} {f : ι → Series K n} {y : ι → L} (h : ∀ i ∈ I, IsJet J j μ (f i) (y i))
    (hj : j ≤ M) (hμ : μ ≤ M) : IsJet J j μ (∑ i ∈ I, f i) (∑ i ∈ I, y i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact zero hj hμ
  | insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- **Multiplicativity.** -/
theorem mul (h : IsJet J j μ f y) (h' : IsJet J j' μ g z) (room : j + j' ≤ M) : IsJet J (j + j') μ (f * g) (y * z) := by
  obtain ⟨le, i, rfl, rfl, same⟩ := h
  obtain ⟨-, i', rfl, rfl, same'⟩ := h'
  exact (IsJet.mono (J.laws.mul i i' room) le).congr (agree_mul same same')

/-- The same function, at a higher level. -/
theorem raise (h : IsJet J j μ f y) (e : ℕ) (room : j + e ≤ M) : IsJet J (j + e) μ (X ^ e * f) y := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    obtain ⟨le, i, level, rfl, same⟩ := ih (by omega)
    rw [← add_assoc, ← level, add_comm e, pow_add, mul_assoc]
    exact (IsJet.mono (J.laws.raise i (by omega)) le).congr (agree_mul (fun _ _ => rfl) same)

/-- A factor `X ^ e` adds `e` to both the level and the precision. -/
theorem shift (e : ℕ) (hj : j + e ≤ M) (hμ : μ + e ≤ M) : IsJet J (j + e) (μ + e) (X ^ e * f) y ↔ IsJet J j μ f y := by
  constructor
  · induction e with
    | zero => simp
    | succ e ih =>
      rintro ⟨-, i, level, rfl, same⟩
      have zero : coeff 0 (J.series i) = 0 := by rw [same 0 (by omega), coeff_X_pow_mul', ite_eq_right (by omega)]
      have lower := IsJet.mono (μ' := μ + e) (J.laws.lower i (by omega) zero) (by omega)
      rw [level] at lower
      refine ih (by omega) (by omega) (lower.congr fun k hk => ?_)
      rw [coeff_drop, same _ (by omega), pow_succ', mul_assoc, coeff_succ_X_mul]
  · intro h
    obtain ⟨g, hg, same⟩ := h.extend
    refine ((hg.raise e hj).mono hμ).congr fun k hk => ?_
    simp only [coeff_X_pow_mul']
    split_ifs
    exacts [same _ (by omega), rfl]

/-- **Uniqueness.** If the precision exceeds the level, the series determines the value. -/
theorem unique (h : IsJet J j μ f y) (h' : IsJet J j μ f z) (lt : j < μ) : y = z := by
  have := h.1
  obtain ⟨-, i, level, value, same⟩ : IsJet J 0 1 0 (y - z) :=
    (shift j (by omega) (by omega)).1 (by simpa using (h.sub h').mono (μ' := 1 + j) (by omega))
  exact sub_eq_zero.1 (value ▸ J.laws.unique i level ((same 0 Nat.one_pos).trans (map_zero _)))

/-- A function of low level whose value is zero is zero. -/
theorem injective (h : IsJet J σ.degree μ f 0) : ∀ k < μ, coeff k f = 0 := fun k hk => by
  obtain ⟨le, i, level, value, same⟩ := h
  exact same k hk ▸ J.laws.injective i level value k (hk.trans_le le)

/-- At any lower level, too, a function whose value is zero has the leading coefficient zero. -/
theorem leading_eq_zero (h : IsJet J j μ f 0) (low : j ≤ σ.degree) (pos : 0 < μ) : coeff 0 f = 0 := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le low
  obtain ⟨i, level, -⟩ := J.laws.onto 0
  have room : σ.degree < M := by have := σ.slack_pos; unfold CurveShape.full at level; omega
  have := he ▸ (shift e (by omega) (by omega)).2 (h.mono (μ' := 1) pos)
  exact (coeff_X_pow_mul f e 0).symm.trans (this.injective _ (by omega))

/-- **Interpolation.** -/
theorem exists_leading (J : Jets K σ M n L) (α : Fin n → K) : ∃ f y, IsJet J σ.slack M f y ∧ coeff 0 f = α := by
  obtain ⟨i, level, leading⟩ := J.laws.interpolate α
  exact ⟨_, _, level ▸ entry J i, leading⟩

/-- Every element of `L` is a value. -/
theorem exists_series (J : Jets K σ M n L) (y : L) : ∃ f, IsJet J σ.full M f y := by
  obtain ⟨i, level, rfl⟩ := J.laws.onto y
  exact ⟨_, level ▸ entry J i⟩

end IsJet

end RigidMatrices.Claims
