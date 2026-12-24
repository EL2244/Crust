import RigidMatrices.RankCode.Words

/-!
# A norm form, evaluated at codewords

Every finite field has a form `a² + a b + γ b²` that vanishes only for `a = b = 0`. Nested `k` times, it gives such a
form in `2 ^ k` variables, which we use in place of the paper's norm of a field extension. The form can vanish on
matrices that are not zero. But if they are codewords, it is applied to their leading coefficients, so the result has a
leading term whose exponents are multiples of `2 ^ k`.
-/

noncomputable section

namespace RigidMatrices.RankCode

variable {L : Type} [Field L] {ω γ a b : L} {S z i j : ℕ} {A B : Matrix ℕ ℕ L}

/-- The form `a² + a b + γ b²` has only the trivial zero. -/
def Anisotropic (γ : L) : Prop := ∀ a b : L, a * a + a * b + γ * (b * b) = 0 → a = 0 ∧ b = 0

/-- Every finite field has such a form. -/
theorem exists_anisotropic (L : Type) [Field L] [Finite L] : ∃ γ : L, Anisotropic γ := by
  -- The map `x ↦ x² + x` takes the value 0 twice, so it misses some value.
  have : ¬Function.Surjective fun x : L => x * x + x := fun onto => by
    simpa using Finite.injective_iff_surjective.2 onto (a₁ := -1) (a₂ := 0) (by simp)
  obtain ⟨c, hc⟩ := not_forall.1 this
  refine ⟨-c, fun a b zero => ?_⟩
  obtain rfl : b = 0 := not_not.1 fun ne => hc ⟨a / b, by field_simp; linear_combination zero⟩
  simpa using zero

/-- The form `A² + A B + γ B²`, at two matrices. -/
def quadraticForm (S : ℕ) (γ : L) (A B : Matrix ℕ ℕ L) : Matrix ℕ ℕ L :=
  mulBelow S A A + mulBelow S A B + γ • mulBelow S B B

/-- The nested form in the matrices `M t` with `t < 2 ^ k`. -/
def normForm (S : ℕ) (γ : L) : ℕ → (ℕ → Matrix ℕ ℕ L) → Matrix ℕ ℕ L
  | 0, M => M 0
  | k + 1, M => quadraticForm S γ (normForm S γ k M) (normForm S γ k fun t => M (2 ^ k + t))

theorem normForm_zero (k : ℕ) : normForm S γ k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => ext; simp [normForm, ih, quadraticForm, mulBelow_apply]

/-- The leading coefficient of the form is the form of the leading coefficients, up to a power of `ω`. -/
theorem Leading.quadraticForm (hA : Leading ω S z i j a A) (hB : Leading ω S z i j b B) :
    Leading ω S (z + z) (i + i) (j + j) ((a * a + a * b + γ * (b * b)) * ω ^ (j * i)) (quadraticForm S γ A B) := by
  rw [add_mul, add_mul, mul_assoc γ]
  exact ((hA.mul hA).add (hA.mul hB)).add ((hB.mul hB).smul γ)

/-- `M` has a leading term whose exponents are `D` times numbers below `z`. Its coefficient is not zero, unless the
exponents are zero and the statement `excuse` holds. -/
def LeadsUnless (ω : L) (S D z : ℕ) (M : Matrix ℕ ℕ L) (excuse : Prop) : Prop :=
  ∃ i < z, ∃ j < z, ∃ a, Leading ω S (D * z) (D * i) (D * j) a M ∧ (a = 0 → i = 0 ∧ j = 0 ∧ excuse)

/-- The quadratic form doubles the later of the two leading exponents. -/
theorem LeadsUnless.quadraticForm {D : ℕ} {P Q : Prop} (hA : LeadsUnless ω S D z A P) (hB : LeadsUnless ω S D z B Q)
    (ne : ω ≠ 0) (form : Anisotropic γ) (pos : 0 < D) : LeadsUnless ω S (D + D) z (quadraticForm S γ A B) (P ∧ Q) := by
  have scale {m m' : ℕ} (h : m < m') : D * m < D * m' := Nat.mul_lt_mul_of_pos_left h pos
  -- It is enough to know the coefficients of both matrices at one exponent.
  suffices ∃ i < z, ∃ j < z, ∃ a b, Leading ω S (D * z) (D * i) (D * j) a A ∧ Leading ω S (D * z) (D * i) (D * j) b B ∧
      (a = 0 ∧ b = 0 → i = 0 ∧ j = 0 ∧ P ∧ Q) by
    obtain ⟨i, hi, j, hj, a, b, hA, hB, zero⟩ := this
    simp only [LeadsUnless, add_mul]
    exact ⟨i, hi, j, hj, _, hA.quadraticForm hB,
      fun h => zero (form _ _ ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ ne)))⟩
  obtain ⟨i, hi, j, hj, a, hA, zeroA⟩ := hA
  obtain ⟨i', hi', j', hj', b, hB, zeroB⟩ := hB
  obtain lt | ⟨rfl, rfl⟩ | lt : (i < i' ∨ i = i' ∧ j < j') ∨ (i = i' ∧ j = j') ∨ (i' < i ∨ i' = i ∧ j' < j) := by omega
  · exact ⟨i', hi', j', hj', 0, b, hA.later (lt.imp scale (.imp (congrArg _) scale)) (scale hj'), hB,
      fun h => by have := zeroB h.2; omega⟩
  · exact ⟨i, hi, j, hj, a, b, hA, hB, by tauto⟩
  · exact ⟨i, hi, j, hj, a, 0, hA, hB.later (lt.imp scale (.imp (congrArg _) scale)) (scale hj),
      fun h => by have := zeroA h.1; omega⟩

/-- **The norm form of codewords has a leading term with exponents divisible by `2 ^ k`**, unless they all vanish. -/
theorem leading_normForm (ne : ω ≠ 0) (form : Anisotropic γ) (pos : 0 < z) (k : ℕ) {M : ℕ → Matrix ℕ ℕ L}
    (words : ∀ t < 2 ^ k, Codeword ω S z (M t)) :
    LeadsUnless ω S (2 ^ k) z (normForm S γ k M) (∀ t < 2 ^ k, VanishesBelow S (M t)) := by
  induction k generalizing M with
  | zero =>
    simp only [LeadsUnless, pow_zero, one_mul, Nat.lt_one_iff, forall_eq, normForm] at words ⊢
    by_cases zero : VanishesBelow S (M 0)
    · exact ⟨0, pos, 0, pos, 0, ⟨pos, .of_vanishes (by simpa using zero)⟩, fun _ => ⟨rfl, rfl, zero⟩⟩
    · obtain ⟨i, hi, j, a, ha, lead⟩ := words.exists_leading zero
      exact ⟨i, hi, j, lead.lt, a, lead, fun h => absurd h ha⟩
  | succ k ih =>
    have halves {p : ℕ → Prop} : (∀ t < 2 ^ (k + 1), p t) ↔ (∀ t < 2 ^ k, p t) ∧ ∀ t < 2 ^ k, p (2 ^ k + t) :=
      ⟨fun h => ⟨fun t _ => h t (by omega), fun t _ => h _ (by omega)⟩, fun h t _ =>
        (Nat.lt_or_ge t (2 ^ k)).elim (h.1 t) fun le => Nat.add_sub_cancel' le ▸ h.2 (t - 2 ^ k) (by omega)⟩
    rw [halves] at words ⊢
    rw [pow_succ, mul_two]
    exact (ih words.1).quadraticForm (ih words.2) ne form (Nat.two_pow_pos k)

end RigidMatrices.RankCode
