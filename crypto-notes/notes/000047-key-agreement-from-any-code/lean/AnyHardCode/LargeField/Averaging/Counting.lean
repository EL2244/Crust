import AnyHardCode.Calculus.Split
import AnyHardCode.LargeField.Averaging.Chains
import AnyHardCode.Tactic.Derive

/-! # Counting without negation

Section 3.4. No line says that a line `Y i` is false. But if exactly `t + 1` of the lines are true, then "`Y i` is false" can be
said as "more than `t` of the others are true". So we suppose that more than `t` are true, and reason as if we had negation.
A contradiction then shows that more than `t + 1` are true, and we start again. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Finset

variable {F : Type} [Field F] {ι : Type} [Fintype ι] [Coded ι] [DecidableEq ι] {t : ℕ} {s : F} {u : ι → F}

/-- A field element for each index. -/
def label (i : ι) : F := ((allOf ι).idxOf i : ℕ)

theorem label_injective (few : Fintype.card ι < ringChar F) : Function.Injective (label : ι → F) := fun i j eq =>
  have small (i : ι) : (allOf ι).idxOf i < ringChar F := List.idxOf_le_length.trans_lt (by simpa using few)
  (List.idxOf_inj (mem_allOf i)).1 (CharP.natCast_injOn_Iio F (ringChar F) (small i) (small j) eq)

/-- The first `t` moments of `u` vanish, and the next one is `s`. For `s ≠ 0`, this takes more than `t` nonzero entries. -/
def HasMoments (t : ℕ) (s : F) (u : ι → F) : Prop := ∀ k ≤ t, ∑ i, u i * label i ^ k = if k = t then s else 0

/-- By Vandermonde's determinant, only the zero vector has as many vanishing moments as it has entries. -/
theorem HasMoments.eq_zero (few : Fintype.card ι < ringChar F) (h : HasMoments (Fintype.card ι) s u) : s = 0 := by
  let e := (Fintype.equivFin ι).symm
  obtain rfl : u = 0 := e.surjective.injective_comp_right <|
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ((label_injective few).comp e.injective) fun k =>
      (e.sum_comp fun i => u i * label i ^ k.1).trans ((h k k.2.le).trans (ite_eq_right k.2.ne))
  simpa using (h _ le_rfl).symm

/-- A vector that vanishes at `j` gives one with a further vanishing moment, which also uses `j`. -/
theorem HasMoments.succ (few : Fintype.card ι < ringChar F) (h : HasMoments t s u) {j : ι} (zero : u j = 0) :
    ∀ k ≤ t + 1, ∑ i, u i * (label i - label j)⁻¹ * (label i ^ k - label j ^ k) = if k = t + 1 then s else 0
  | 0, _ => by simp
  | k + 1, le => by
    have expand (i : ι) : u i * (label i - label j)⁻¹ * (label i ^ (k + 1) - label j ^ (k + 1)) =
        u i * label i ^ k + label j * (u i * (label i - label j)⁻¹ * (label i ^ k - label j ^ k)) := by
      by_cases eq : i = j
      · simp [eq, zero]
      · linear_combination u i * label i ^ k * inv_mul_cancel₀ (sub_ne_zero.2 ((label_injective few).ne eq))
    simp only [expand, sum_add_distrib, ← mul_sum, h k (by omega), h.succ few zero k (by omega)]
    simp [show k ≠ t + 1 by omega]

variable [Fintype F] [Coded F]

/-- The gate that says that more than `t` of its inputs are true. It is the paper's `Th_t`. -/
@[efficient] def moreThan (F ι : Type) [Field F] [Fintype F] [Coded F] [Fintype ι] [Coded ι] [DecidableEq ι] (t : ℕ) :
    Gate F ι :=
  .ofEquations (fun s u (k : Fin (t + 1)) => ∑ i, u i * label i ^ k.1 - if k.1 = t then s else 0) fun _ _ _ _ _ _ => by
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    split_ifs <;> ring

theorem shares_moreThan : (moreThan F ι t).Shares s u ↔ HasMoments t s u := by
  simp only [moreThan, Gate.shares_ofEquations, sub_eq_zero]
  exact ⟨fun h k le => h ⟨k, Nat.lt_succ_of_le le⟩, fun h k => h k (Nat.le_of_lt_succ k.2)⟩

/-- More than `t` of the lines other than `Y j` are true. This stands in for the negation of `Y j`. -/
@[efficient] def others (Y : ι → Line F) (t : ℕ) (j : ι) : Line F := gate ((moreThan F ι t).without {j}) Y

/-- One true line is more than none. -/
@[efficient] def moreThanNone (Y : ι → Line F) (o : ι) : Y o ⊢ gate (moreThan F ι 0) Y :=
  disjunct Y o ≫ relax _ _ Y fun s u h => shares_moreThan.2 fun k le => by simpa [Nat.le_zero.1 le] using h

/-- **Step (2).** A line together with its supposed negation raises the count. -/
@[efficient] def clash (few : Fintype.card ι < ringChar F) (Y : ι → Line F) (t : ℕ) (j : ι) :
    Y j ⋏ others Y t j ⊢ gate (moreThan F ι (t + 1)) Y :=
  inAnd (each fun _ : Unit => .refl (Y j)) (.refl _) ≫
  quadratic (τ := ι ⊕ ι) (A := fun _ => Y j) (A' := Y) (B := Y) (.all F Unit) ((moreThan F ι t).without {j}) _ (fun _ => ())
    (fun w => Sum.elim (fun i => i) (fun i => i) w) (fun w => Sum.elim (fun i => i) (fun _ => j) w)
    (fun w => Sum.elim (fun i => (label i - label j)⁻¹) (fun i => -(label i - label j)⁻¹) w)
    (fun | .inl _ => right | .inr _ => left) fun a c s u same shares => shares_moreThan.2 fun k le => by
      obtain ⟨moments, zero⟩ := Gate.shares_without.1 shares
      have next := (shares_moreThan.1 moments).succ few (zero j (mem_singleton_self j)) k le
      rw [Gate.sum_terms, Fintype.sum_sum_type, ← sum_add_distrib, ← mul_zero a, ← mul_ite, ← next, mul_sum]
      exact sum_congr rfl fun i _ => by simp only [Sum.elim_inl, Sum.elim_inr, Gate.shares_all.1 same]; ring

/-- **The excluded middle.** To derive `Θ`, we may suppose for each `i` either `Y i` or its substitute for a negation, and we
may stop as soon as the count has gone up. -/
@[efficient] def excludedMiddle {Γ Θ : Line F} (few : Fintype.card ι < ringChar F) (Y : ι → Line F) (o : ι) (known : Γ ⊢ Y o)
    (d : ∀ t, Γ ⋏ (⋀ i, others Y t i ⋎ Y i) ⊢ Θ ⋎ gate (moreThan F ι (t + 1)) Y) : Γ ⊢ Θ :=
  let state (t : ℕ) := Γ ⋏ (Θ ⋎ gate (moreThan F ι t) Y)
  let start : Γ ⊢ state 0 := derive premise => premise & .inr (moreThanNone Y o ⟮known ⟮premise⟯⟯)
  let restart (t : ℕ) : state t ⊢ state (t + 1) := derive premise & progress =>
    premise & progress.elim .inl fun many => d t ⟮premise, .all fun i => split (moreThan F ι t) Y i ⟮many⟯⟯
  let tooMany : gate (moreThan F ι (Fintype.card ι)) Y ⊢ Θ := absent _ Y Θ fun _ _ h => (shares_moreThan.1 h).eq_zero few
  start ≫ .iterate state (Fintype.card ι) (fun t => restart t) ≫ right ≫ either (.refl Θ) tooMany

end AnyHardCode.LargeField
