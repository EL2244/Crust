import LargeCoefficients.Background.Agreement
/-!
# Spread rows (Lemma 4.1)

Nearly every row can be replaced, without lowering `a`, by a random row that agrees with it on at most `w` vertices and
looks uniform on the others. Here a row is any function from vertices `V` to labels `A`.
-/
noncomputable section
namespace LargeCoefficients
open Finset
open Set (EqOn)
variable {V A : Type} [Fintype A] {X X' : Set (V → A)} {I : Finset V} {x x' : V → A}

/-- Some random member of `X` is spread over the restriction of `x` to `I`. It agrees with `x` on `I`, and away from `I`
each prescribed label costs it a factor `2 / |A|` in probability. -/
def Spread (X : Set (V → A)) (I : Finset V) (x : V → A) : Prop :=
  ∃ ν : Law (V → A), (∀ x' ∈ ν.support, x' ∈ X ∧ EqOn x' x I) ∧
    ∀ (J : Finset V) γ, Disjoint J I → ν.pr (EqOn · γ J) ≤ (2 / Fintype.card A) ^ #J

/-- The restriction of `x` to `I` attains the number `r`. -/
def Attains (X : Set (V → A)) (a : (V → A) → ℝ) (r : ℝ) (I : Finset V) (x : V → A) : Prop :=
  Spread {x' | x' ∈ X ∧ r ≤ a x'} I x

variable [Fintype V] [Nonempty A]

/-- A set of measure more than `2⁻ʷ` is spread over some partial row on fewer than `w` vertices. -/
theorem exists_spread {w : ℕ} (large : (1 / 2) ^ w < (unif (V → A)).pr (· ∈ X)) : ∃ I x, #I < w ∧ Spread X I x := by
  classical
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have agree := pr_eqOn (V := V) (A := A)
  unfold Spread
  generalize (Fintype.card A : ℝ) = c at hA agree
  -- Take the partial row over which the density of `X`, halved for each vertex, is largest.
  let part (I : Finset V) (x : V → A) := (unif (V → A)).pr fun x' => x' ∈ X ∧ EqOn x' x I
  obtain ⟨⟨I, x⟩, best⟩ := Finite.exists_max fun p : Finset V × (V → A) => (c / 2) ^ #p.1 * part p.1 p.2
  have lower : (1 / 2) ^ w < (c / 2) ^ #I * part I x := large.trans_le (by simpa [part] using best (∅, x))
  have upper : (c / 2) ^ #I * part I x ≤ (1 / 2) ^ #I := calc
    _ ≤ (c / 2) ^ #I * (1 / c) ^ #I :=
      mul_le_mul_of_nonneg_left (agree I x ▸ Law.pr_mono _ fun _ h => h.2) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; field_simp
  have pos : 0 < part I x := (mul_pos_iff_of_pos_left (by positivity)).1 (lt_trans (by positivity) lower)
  refine ⟨I, x, ?_, (unif _).cond _, fun x' h => ((Law.mem_support_cond pos).1 h).2, fun J γ hJ => ?_⟩
  · by_contra h
    exact (lower.trans_le upper).not_ge (pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.1 h))
  · rw [Law.pr_cond pos, div_le_iff₀ pos]
    have joined := best (I ∪ J, J.piecewise γ x)
    rw [card_union_of_disjoint hJ.symm, pow_add, mul_assoc] at joined
    calc _ ≤ part (I ∪ J) (J.piecewise γ x) := Law.pr_mono _ fun x' h => by grind [EqOn, Finset.piecewise]
      _ = (2 / c) ^ #J * ((c / 2) ^ #J * part (I ∪ J) (J.piecewise γ x)) := by
        rw [← mul_assoc, ← mul_pow, show 2 / c * (c / 2) = 1 by field_simp, one_pow, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left joined (by positivity)) (by positivity)

/-- **Lemma 4.1.** Outside a set of measure `2⁻ʷ`, every row of `X` has a part on at most `w` vertices that attains its
value. -/
theorem spread_rows (X : Set (V → A)) (a : (V → A) → ℝ) (w : ℕ) :
    ((unif (V → A)).pr fun x => x ∈ X ∧ ¬∃ I, #I ≤ w ∧ Attains X a (a x) I x) ≤ (1 / 2) ^ w := by
  by_contra large
  -- Otherwise the exceptions themselves are spread over some partial row, and the lowest of them is no exception.
  obtain ⟨I, x₀, small, ν, inside, spread⟩ :=
    exists_spread (X := {x | x ∈ X ∧ ¬∃ I, #I ≤ w ∧ Attains X a (a x) I x}) (not_le.1 large)
  obtain ⟨x, hx, lowest⟩ := ν.support.exists_min_image a ν.support_nonempty
  refine (inside x hx).1.2 ⟨I, small.le, ν, fun x' hx' => ⟨⟨(inside x' hx').1.1, lowest x' hx'⟩, fun u hu => ?_⟩, spread⟩
  rw [(inside x' hx').2 hu, (inside x hx).2 hu]

end LargeCoefficients
