import OneHardCode.Objects.Masks

/-!
# Substituting one masking procedure into another

The secret of one procedure is hidden by a second one, and the two public parts are multiplied out (`combine`). If all index sets
have at most `Y` elements, this costs a fixed power of `Y` in security. There will be polylogarithmically many such steps.
-/

noncomputable section
namespace OneHardCode.Stretch
open Complexity Fintype

/-- A bound on the sizes of index sets, and the error of the procedures that one starts from. -/
structure Budget where
  Y : ℕ
  ε : ℝ
  two : 2 ≤ Y
  nonneg : 0 ≤ ε

variable {I J ι κ P Q V : Type} [Fintype ι] [Fintype κ] [AddCommGroup P] [AddCommGroup Q] [AddCommGroup V] {b : Budget}
  {a c m n : ℕ}

/-- The error after `n` steps. -/
def Budget.after (b : Budget) (n : ℕ) : ℝ := ((b.Y : ℝ) ^ 20) ^ n * b.ε

theorem Budget.after_mono (b : Budget) (le : m ≤ n) : b.after m ≤ b.after n :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast one_le_two.trans b.two)) le) b.nonneg

theorem Budget.le_after (b : Budget) (n : ℕ) : b.ε ≤ b.after n := le_trans (by simp [after]) (b.after_mono n.zero_le)

/-- Index sets of `y` bits, and `k` bits of security. -/
def Budget.ofBits (y k : ℕ) : Budget := ⟨2 ^ (y + 1), 1 / 2 ^ k, by have := Nat.two_pow_pos y; omega, by positivity⟩

theorem Budget.pow_le {y k : ℕ} (le : m ≤ y) : 2 ^ m ≤ (ofBits y k).Y := Nat.pow_le_pow_right two_pos (by omega)

theorem Budget.after_le {y k : ℕ} (le : (y + 1) * 20 * n + m ≤ k) : (ofBits y k).after n ≤ 1 / 2 ^ m := by
  simp only [after, ofBits, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
  exact pow_le_pow_right₀ one_le_two le

/-- The space `V` has at most `Y ^ a` coordinates. -/
def Fits (b : Budget) (a : ℕ) (V : Type) [AddCommGroup V] [Module F2 V] : Prop := dim V ≤ b.Y ^ a

/-- A procedure may fail rarely, since it need not be samplable and can be conditioned on success. -/
theorem hides_of_mostly {R : I → P → Prop} {ε δ : ℝ} (dummy : Law P) (rare : δ < 1)
    (h : ∀ i, ∃ μ : Law P, μ ∼[ε] dummy ∧ (μ.pr fun p => ¬R i p) ≤ δ) : Hides (δ + ε) R := by
  refine ⟨dummy, fun i => ?_⟩
  obtain ⟨μ, near, fails⟩ := h i
  exact ⟨μ.cond (R i), (Near.of_close ((close_cond μ _).mono fails).symm).trans near,
    fun p hp => ((Law.mem_support_cond (by rw [Law.pr_not] at fails; linarith)).1 hp).2⟩

section
variable [Module F2 P] [Finite P] [Module F2 Q] [Finite Q] [Module F2 V]

theorem Fits.bit : Fits b 0 F2 := by simp [Fits]

theorem Fits.list (few : card ι ≤ b.Y) (h : Fits b a P) : Fits b (a + 1) (ι → P) := by
  rw [Fits, dim_fun, pow_succ']; exact Nat.mul_le_mul few h

theorem Fits.table (rows : card ι ≤ b.Y) (columns : card κ ≤ b.Y) (h : Fits b a P) : Fits b (a + 2) (ι × κ → P) :=
  le_trans (by simp [mul_assoc]) ((h.list columns).list rows)

theorem Fits.matrix (rows : card ι ≤ b.Y) (columns : card κ ≤ b.Y) : Fits b 2 (Matrix ι κ F2) :=
  le_trans (by simp) ((Fits.bit.list columns).list rows)

theorem Fits.pair (h : Fits b a P) (h' : Fits b c Q) (le : c ≤ a := by omega) : Fits b (a + 1) (P × Q) := by
  rw [Fits, dim_prod, pow_succ']
  exact (Nat.add_le_add h (le_trans h' (Nat.pow_le_pow_right (two_pos.trans_le b.two) le))).trans
    ((two_mul _).ge.trans (Nat.mul_le_mul_right _ b.two))

/-- One step: hide the secret `j` of the first procedure by the second, and publish a bilinear function of the public parts. -/
theorem combine {R : I → P → J → Prop} {R' : J → Q → Prop} {R'' : I → V → Prop} (h : Hides (b.after n) fun i p => ∃ j, R i p j)
    (h' : Hides (b.after n) R') (hP : Fits b a P) (hQ : Fits b c Q) (B : P → Q → V)
    (H : ∀ i p j q, R i p j → R' j q → R'' i (B p q)) (small : a + c ≤ 18 := by omega)
    (left : ∀ q, Affine fun p => B p q := by affine) (right : ∀ p, Affine fun q => B p q := by affine) :
    Hides (b.after (n + 1)) R'' := by
  refine ((h.seq h').map_ands id (Ands.biaffine B left right) fun i p ⟨j, one, two⟩ => H i _ j _ one two).mono ?_
  have pos := two_pos.trans_le b.two
  have gates : 2 * (dim P * dim Q + 1) ≤ b.Y ^ 20 := by
    have := (Nat.mul_le_mul hP hQ).trans ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right pos small))
    have := Nat.mul_le_mul_left (b.Y ^ 18) (Nat.pow_le_pow_left b.two 2)
    have := pow_pos pos 18
    linarith
  have gates : (2 * (dim P * dim Q + 1) : ℝ) ≤ (b.Y : ℝ) ^ 20 := by exact_mod_cast gates
  have step : b.after (n + 1) = (b.Y : ℝ) ^ 20 * b.after n := by rw [Budget.after, Budget.after, pow_succ' _ n, mul_assoc]
  push_cast
  linarith [mul_le_mul_of_nonneg_right gates (b.nonneg.trans (b.le_after n))]

end

theorem exists_numbering (ι : Type) [Fintype ι] [Nonempty ι] (h : card ι ≤ n) : ∃ read : Fin n → ι, Function.Surjective read :=
  Function.exists_surjective_iff.2 ⟨inferInstance, Function.Embedding.nonempty_of_card_le (by simpa using h)⟩

end OneHardCode.Stretch
