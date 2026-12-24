import RefutingSat.Dense.Walks.Operators
import RefutingSat.Dense.Walks.Powers

/-!
# Differences of solutions (Lemma 10.6)

The difference of two solutions violates few of the homogeneous equations. By expansion, such an assignment is either
nearly zero or nearly balanced. We *read* its sum over a word from the endpoints of a walk that absorbs the word. Close
assignments have close readings, even at the variables where they differ. The paper reads through unfoldings for the
same purpose.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity

variable {V I : Type} [Fintype V] [Nonempty V] [Fintype I] (H : System V I) {Λ : ℕ}

/-! ## Weight and error -/

/-- The share of ones in `z`. -/
def weight (z : V → F2) : ℝ := (unif V).pr (z · ≠ 0)

theorem weight_zero : weight (0 : V → F2) = 0 := by simp [weight]

theorem weight_triangle (x y z : V → F2) : weight (x + z) ≤ weight (x + y) + weight (y + z) :=
  have : ∀ a b c : F2, a + c ≠ 0 → a + b ≠ 0 ∨ b + c ≠ 0 := by decide
  Law.pr_le_add _ fun a => this (x a) (y a) (z a)

/-- A random equation of the system. -/
def given : Law (Equation V) := (unif V).bind fun a => (H.equation a).map fun e => ([a, e.1, e.2.1], e.2.2)

/-- `z` violates at most a share `1 / Λ³` of the homogeneous equations. -/
def Near (Λ : ℕ) (z : V → F2) : Prop := H.homogeneous.error z ≤ tiny Λ 3

omit [Fintype I] in
theorem wrong_given (x : V → F2) : wrong x (given H) = H.error x :=
  have : ∀ a b c y : F2, a + (b + (c + 0)) + y ≠ 0 ↔ a + b + c ≠ y := by decide
  (unif V).ex_congr fun a => (H.equation a).pr_congr fun _ => this _ _ _ _

omit [Fintype I] in
theorem homogeneous_error (z : V → F2) : H.homogeneous.error z = (given H).pr (total z ·.1 ≠ 0) :=
  have : ∀ a b c : F2, a + b + c ≠ 0 ↔ a + (b + (c + 0)) ≠ 0 := by decide
  (unif V).ex_congr fun a => (H.equation a).pr_congr fun _ => this _ _ _

omit [Fintype I] in
theorem error_add (x z : V → F2) : H.error (x + z) ≤ H.error x + H.homogeneous.error z := by
  have : ∀ a b y : F2, a + b + y ≠ 0 → a + y ≠ 0 ∨ b ≠ 0 := by decide
  rw [homogeneous_error, ← wrong_given, ← wrong_given]
  exact Law.pr_le_add _ fun e => by rw [residue, total_add]; exact this _ _ _

theorem stepError_add (x z : V → F2) (a : V) :
    H.stepError (x + z) a ≤ H.stepError x a + H.homogeneous.stepError z a := by
  have : ∀ a a' S S' T T' y : F2, a + a' + (S + S') + (T + T') ≠ y → a + S + T ≠ y ∨ a' + S' + T' ≠ 0 := by decide
  simp only [System.stepError, ← Law.ex_add, Pi.add_apply, Finset.sum_add_distrib, System.homogeneous, Law.pr_map]
  exact Law.ex_mono _ fun S => Law.pr_le_add _ fun s => this _ _ _ _ _ _ _

/-! ## Expansion -/

theorem abs_ex_mul_le {α : Type} (μ : Law α) {f g δ : α → ℝ} {γ M : ℝ} (nonneg : 0 ≤ γ) (hf : ∀ a, |f a| ≤ M)
    (hg : ∀ a, g a ^ 2 = 1) (mixes : (μ.ex fun a => δ a ^ 2) ≤ γ ^ 2 * μ.ex fun a => f a ^ 2) :
    |μ.ex fun a => g a * δ a| ≤ γ * M := by
  obtain ⟨a⟩ := μ.nonempty
  have bounded : (μ.ex fun a => f a ^ 2) ≤ M ^ 2 := μ.ex_le_const fun a => by nlinarith [abs_le.1 (hf a)]
  refine abs_le_of_sq_le_sq ((μ.ex_mul_sq_le g δ).trans ?_) (mul_nonneg nonneg ((abs_nonneg _).trans (hf a)))
  simp only [hg, Law.ex_const, one_mul, mul_pow]
  exact mixes.trans (mul_le_mul_of_nonneg_left bounded (sq_nonneg γ))

section
variable {H} (quasi : H.Quasirandom Λ) (large : Large Λ)
include quasi large

/-- The variables of a random equation are nearly uniform. -/
theorem load_given {g : V → ℝ} {M : ℝ} (nonneg : ∀ a, 0 ≤ g a) (le : ∀ a, g a ≤ M) :
    load g (given H) ≤ 3 * (unif V).ex g + 2 * (tiny Λ 40 * M) := by
  have bounded (a) : |g a| ≤ M := (abs_of_nonneg (nonneg a)).le.trans (le a)
  have second := abs_ex_mul_le _ (large.tiny_pos 40).le bounded (fun _ => one_pow 2) (quasi.mixes_second g)
  have third := abs_ex_mul_le _ (large.tiny_pos 40).le bounded (fun _ => one_pow 2) (quasi.mixes_third g)
  simp only [one_mul, Law.ex_sub, Law.ex_const, abs_le] at second third
  simp only [load, given, Law.ex_bind, Law.ex_map, total_cons, total_nil, add_zero, Law.ex_add, Law.ex_const]
  linarith [second.2, third.2]

/-- **Lemma 10.6(d).** If the sign of the third variable is mostly the product of the other two, then the bias is close
to its own square. -/
theorem dichotomy (z : V → F2) : |weight z * (1 - 2 * weight z)| ≤ H.homogeneous.error z + tiny Λ 40 := by
  obtain ⟨s, hs⟩ : ∃ s : V → ℝ, ∀ a, s a = bitSign (z a) := ⟨_, fun _ => rfl⟩
  have bounded (a) : |s a| ≤ 1 := by rw [hs, abs_bitSign]
  have mean : (unif V).ex s = 1 - 2 * weight z := by
    rw [Law.ex_congr _ hs, Law.ex_bitSign, weight, Law.pr_congr _ fun a => (not_iff_comm.1 F2.ne_one_iff).symm]
  have second := abs_ex_mul_le _ (g := s) (large.tiny_pos 40).le bounded (fun _ => by rw [hs, bitSign_sq])
    (quasi.mixes_second s)
  have third := abs_ex_mul_le _ (large.tiny_pos 40).le bounded (fun _ => one_pow 2) (quasi.mixes_third s)
  have close : |((unif V).ex fun a => (H.equation a).ex fun e => s e.2.1) -
      (unif V).ex fun a => s a * (H.equation a).ex fun e => s e.1| ≤ 2 * H.homogeneous.error z := by
    simp only [System.error, System.homogeneous, Law.pr_map]
    simp only [Law.pr_eq, ← Law.ex_const_mul, hs, ← bitSign_add]
    refine Law.abs_ex_sub_le _ fun a => Law.abs_ex_sub_le _ fun e => ?_
    rcases F2.eq_zero_or_one (z a + z e.1) with h | h <;> rcases F2.eq_zero_or_one (z e.2.1) with h' | h' <;>
      norm_num [h, h', bitSign_zero, bitSign_one, F2.module_add_self, abs_le]
  simp only [one_mul, mul_sub, Law.ex_sub, Law.ex_const, Law.ex_mul_const] at second third
  rw [mean] at second third
  rw [abs_le] at *
  constructor <;> linarith [second.1, second.2, third.1, third.2, close.1, close.2]

/-- Two assignments that violate few equations are very close or far apart. -/
theorem Near.close {z z' : V → F2} (near : Near H Λ z) (near' : Near H Λ z') (le : weight (z + z') ≤ 1 / 4) :
    weight (z + z') ≤ 6 * tiny Λ 3 := by
  have error : H.homogeneous.error (z + z') ≤ tiny Λ 3 + tiny Λ 3 :=
    (error_add H.homogeneous z z').trans (add_le_add near near')
  have := mul_le_mul_of_nonneg_left le (show 0 ≤ weight (z + z') from Law.pr_nonneg _ _)
  linarith [(abs_le.1 (dichotomy quasi large (z + z'))).2, large.gap 3 40, large.tiny_pos 40]

theorem Near.balanced {z : V → F2} (near : Near H Λ z) (far : 1 / 4 < weight z) : 1 / 2 - 4 * tiny Λ 3 ≤ weight z := by
  have : H.homogeneous.error z ≤ tiny Λ 3 := near
  refine not_lt.1 fun low => ?_
  have := mul_le_mul_of_nonneg_left far.le (show 0 ≤ 1 - 2 * weight z by linarith [large.tiny_pos 3])
  linarith [(abs_le.1 (dichotomy quasi large z)).2, large.gap 3 40, large.tiny_pos 40]

theorem ex_stepError_le {z : V → F2} (k : ℕ) (error : H.homogeneous.error z ≤ tiny Λ (k + 1))
    (lt : k + 1 < 40 := by omega) : (unif V).ex (H.homogeneous.stepError z) ≤ 2 * tiny Λ k :=
  (quasi.absorbs_homogeneous z).trans (large.mul_le k (k := k + 1)
    (by linarith [tolerance_eq Λ, large.gap (k + 1) 40, large.tiny_pos 40]))

omit large in
theorem load_shorten_le {g : V → ℝ} (nonneg : ∀ a, 0 ≤ g a) (μ : Law (Equation V)) :
    load g (μ.bind (shorten H)) ≤ Λ * (unif V).ex g :=
  (Reversible.load_shorten quasi.reversible g μ).le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 quasi.few_slots) (Law.ex_nonneg _ _ nonneg))

end

/-! ## Reading an assignment through a walk -/

/-- The sign of the sum of `z` over a state. -/
def character (z : V → F2) (S : I → V) : ℝ := bitSign (∑ i, z (S i))

theorem dot_character (z : V → F2) : dot (character (I := I) z) (character z) = 1 := by
  simp only [dot, character, bitSign_mul_self, Law.ex_const]

/-- The mean sign of the sum of `z` over the endpoints of a walk that absorbs `w`. -/
def reading (z : V → F2) (w : List V) : ℝ := dot (character z) (act H w (character z))

theorem reading_eq_ex (z : V → F2) (e : Equation V) :
    reading H z e.1 = (compress H e).ex fun c => bitSign (∑ i, z (c.1 i)) := by
  simp only [reading, dot, act, run, character, compress, Law.ex_bind, Law.ex_map, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, bitSign_add, Law.ex_const_mul]

theorem ex_reading (z : V → F2) (μ : Law (Equation V)) :
    (μ.ex fun e => reading H z e.1) = 1 - 2 * (μ.bind (shorten H)).pr (total z ·.1 ≠ 0) := by
  rw [Law.pr_congr _ fun e => not_iff_comm.1 F2.ne_one_iff, ← Law.ex_bitSign]
  simp only [reading_eq_ex, Law.ex_bind, shorten, Law.ex_map, total_endpoints]

theorem abs_ex_bitSign_sub_le {α : Type} (μ : Law α) (f g : α → F2) :
    |(μ.ex fun a => bitSign (f a)) - μ.ex fun a => bitSign (g a)| ≤ 2 * μ.pr fun a => f a ≠ g a := by
  rw [Law.pr_eq, ← Law.ex_const_mul]
  refine μ.abs_ex_sub_le fun a => ?_
  rcases F2.eq_zero_or_one (f a) with h | h <;> rcases F2.eq_zero_or_one (g a) with h' | h' <;>
    norm_num [h, h', bitSign_zero, bitSign_one, abs_le]

variable {H}

theorem Reversible.reading_le_one (h : Reversible H) (z : V → F2) (w : List V) : reading H z w ≤ 1 :=
  (h.dot_act_le w _).trans (dot_character z).le

/-- The reading is the true sum, unless `z` violates a step. -/
theorem Reversible.reading_true (h : Reversible H) (z : V → F2) (w : List V) :
    |reading H z w - bitSign (total z w)| ≤ 2 * total (H.homogeneous.stepError z) w := by
  have wrong := h.homogeneous.compress_wrong z (w, 0)
  have signs := abs_ex_bitSign_sub_le (compress H (w, 0)) (fun c => ∑ i, z (c.1 i)) fun _ => total z w
  rw [Law.ex_const, ← reading_eq_ex] at signs
  simp only [compress, absorb_homogeneous, run, Law.pr_bind, Law.pr_map, residue, add_zero] at wrong signs
  linarith

/-- Close assignments have close readings, whatever the word. -/
theorem reading_close (quasi : H.Quasirandom Λ) (z z' : V → F2) (w : List V) :
    reading H z w ≤ reading H z' w + 2 * (Λ * weight (z + z')) := by
  have signs := abs_ex_bitSign_sub_le (compress H (w, 0)) (fun c => ∑ i, z (c.1 i)) fun c => ∑ i, z' (c.1 i)
  have differ : ((compress H (w, 0)).pr fun c => ∑ i, z (c.1 i) ≠ ∑ i, z' (c.1 i)) ≤ Λ * weight (z + z') :=
    calc _ ≤ (compress H (w, 0)).pr fun c => ∃ i, (z + z') (c.1 i) ≠ 0 := Law.pr_mono _ fun c ne =>
          have same : ∀ a b : F2, ¬a + b ≠ 0 → a = b := by decide
          by_contra fun none => ne (Finset.sum_congr rfl fun i _ => same _ _ (not_exists.1 none i))
      _ ≤ Fintype.card (I ⊕ I) * weight (z + z') := Law.pr_exists_le_card_mul_const _ fun i => by
          rw [weight, Law.pr_eq, Law.pr_eq]
          exact (Reversible.ex_endpoint quasi.reversible _ i fun a => if (z + z') a ≠ 0 then 1 else 0).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by rw [Fintype.card_sum, ← two_mul]; exact quasi.few_slots))
          (Law.pr_nonneg _ _)
  rw [← reading_eq_ex, ← reading_eq_ex] at signs
  linarith [(abs_le.1 signs).2]

end RefutingSat.Dense.Walks
