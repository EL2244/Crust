import RandomizedEncodings.Filter.Defs
import RandomizedEncodings.Filter.Exponents
import RandomizedEncodings.Filter.Grading
import RandomizedEncodings.Filter.Polarization

/-!
# The digit-sum filter (Lemma 10.4)

The rows are isolated edges whose sources lie in one range of `q - 1` digit sums. The matrix `A` gives the monomial at
the source of an edge, and `B` reads the coefficient at its target, whose digit sum is higher by `j (q - 1)`. A power
whose digit sum falls short by `q - 1` cannot get there. The weighted sum of the top powers is the sum of the monomials
of the design, which takes each source to its own target and to no other.
-/

noncomputable section

namespace RandomizedEncodings.PowerFilter

open Finset

variable {F : Type} [Field F] [Fintype F] {q j : ℕ}

section Edges
variable {V I : Type} [Fintype V] [DecidableEq V] {μ : I → V × Fin j → ℕ} {i i' : I} {e e' : V × Fin j → ℕ}

/-- A lower power does not lead from the source `e'` to the target `e + μ i`. -/
theorem digitCoeff_low_power [CharP F 2] {k l : ℕ} (hF : Fintype.card F = q ^ j) (hq : 2 ≤ q) (hk : q = 2 ^ k)
    (hμ : ∑ s, μ i s = j * (q - 1)) (h : IsIsolated q μ i e) (close : ∑ s, e' s < ∑ s, e s + (q - 1))
    (hl : l < q ^ j - 1) (hdvd : q - 1 ∣ l) (ξ : V → F) :
    digitCoeff q (e + μ i) (fun β => digitMonomial q e' β * (∑ v, ξ v * β v) ^ l) = 0 := by
  obtain ⟨D, rfl, short⟩ := exists_small_digits (by omega) hl hdvd
  refine digitCoeff_eq_zero hF hq (t := e + μ i) h.fits (hasDegreeLEIn_pow hk ξ D) e' ?_
  simp only [Pi.add_apply, sum_add_distrib]
  omega

/-- The sum of the monomials `μ k` leads there only from the source of the same edge. -/
theorem digitCoeff_sum_monomials [Fintype I] [DecidableEq I] (hF : Fintype.card F = q ^ j) (hq : 2 ≤ q)
    (hμ : ∀ k, ∑ s, μ k s = j * (q - 1)) (h : IsIsolated q μ i e) (h' : IsIsolated q μ i' e')
    (close : ∑ s, e' s < ∑ s, e s + (q - 1)) :
    digitCoeff q (e + μ i) (fun β : V → F => digitMonomial q e' β * ∑ k, digitMonomial q (μ k) β) =
      if i = i' ∧ e = e' then 1 else 0 := by
  have term (k : I) := digitCoeff_monomial (F := F) hF hq (t := e + μ i) h.fits (e := e' + μ k) (by
    simp only [Pi.add_apply, sum_add_distrib, hμ]
    omega)
  simp only [digitCoeff, digitMonomial_add] at term
  simp only [digitCoeff, mul_sum]
  rw [sum_comm]
  simp only [term, h.add_eq_iff h']
  rw [sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

end Edges

variable [CharP F 2]

/-- The sum of the monomials of a design is a weighted sum of top powers along few lines. -/
theorem exists_line_weights {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] {h l : ℕ}
    (hF : Fintype.card F = (2 ^ h * 2 ^ l) ^ j) (g : I → Fin j → G) :
    ∃ (Line : Type) (_ : Fintype Line) (base direction : Line → Option G → F) (weight : Line → F → F),
      Fintype.card Line ≤ Fintype.card G ^ (j * h) ∧ ∀ β : Option G → F,
        ∑ y, ∑ t, weight y t * (∑ v, (base y v + t * direction y v) * β v) ^ (Fintype.card F - 1) =
          ∑ i, digitMonomial (2 ^ h * 2 ^ l) (exponents (2 ^ h) (2 ^ l) (g i)) β := by
  obtain ⟨Y, c, hY, hc⟩ := exists_lines hF g
  have hθ : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hθq : 2 ^ l ≤ 2 ^ h * 2 ^ l := Nat.le_mul_of_pos_left _ (by positivity)
  generalize 2 ^ h = A, 2 ^ l = θ at *
  have parts : (ofDigits (A * θ) fun _ : Fin j => θ - 1) + (ofDigits (A * θ) fun _ : Fin j => A * θ - θ) + 1 =
      Fintype.card F := by
    rw [← ofDigits_add, hF, ← ofDigits_top (hθ.trans hθq), show θ - 1 + (A * θ - θ) = A * θ - 1 by omega]
  generalize (ofDigits (A * θ) fun _ : Fin j => A * θ - θ) = a at hc parts
  refine ⟨Y, inferInstance, fun _ v => v.elim 1 fun _ => 0, fun η v => v.elim 0 η.1, fun η t => c η * coeffWeight a t,
    by simpa using hY, fun β => ?_⟩
  have form (η : G → F) (t : F) :
      ∑ v : Option G, ((v.elim 1 fun _ => 0) + t * v.elim 0 η) * β v = β none + t * ∑ v, η v * β (some v) := by
    simp [Fintype.sum_option, mul_sum, mul_assoc]
  have monomial (i : I) : digitMonomial (A * θ) (exponents A θ (g i)) β =
      β none ^ (Fintype.card F - 1 - a) * ∏ d : Fin j, (β (some (g i d)) ^ (A * θ) ^ (d : ℕ)) ^ (A * θ - θ) := by
    rw [show Fintype.card F - 1 - a = ofDigits (A * θ) fun _ : Fin j => θ - 1 by omega, pow_ofDigits,
      ← prod_mul_distrib, digitMonomial, Fintype.prod_prod_type_right]
    refine prod_congr rfl fun d _ => ?_
    rw [Fintype.prod_option, prod_eq_single (g i d) (fun v _ hv => by simp [exponents, hv]) (by simp)]
    simp [exponents, conjugate]
  simp only [form, monomial, mul_assoc, ← mul_sum, sum_coeffWeight_line (show a < Fintype.card F by omega)]
  rw [← hc fun v => β (some v), mul_sum]
  exact sum_congr rfl fun η _ => mul_left_comm _ _ _

/-- **Lemma 10.4.** Let the field have `q ^ j` elements, where `q = 2 ^ h * 2 ^ l`. Some filter passes the top power and
kills the lower multiples of `q - 1`. With `n = O(2 ^ h * j)` variables, it has the loss `O(n * j)` and `n ^ (j * h)`
lines. -/
theorem exists_digit_filter {h l n k : ℕ} (hF : Fintype.card F = (2 ^ h * 2 ^ l) ^ j) (hk : Fintype.card F ≤ 2 ^ k)
    (h3 : 3 ≤ h * j) (hlow : 2 * j * (2 ^ l - 1) ≤ 2 ^ h * 2 ^ l) (hn : 2 * 2 ^ h * j + 1 ≤ n) :
    ∃ Φ : PowerFilter F, (∀ e < Fintype.card F - 1, 2 ^ h * 2 ^ l - 1 ∣ e → Φ.Kills e) ∧
      Φ.Passes (Fintype.card F - 1) ∧ Φ.Within n (k * n) (64 * (n * j)) (n ^ (j * h)) := by
  have hj : 1 ≤ j := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hA : 2 ≤ 2 ^ h := Nat.one_lt_two_pow (by rintro rfl; omega)
  have hθ : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hq : 2 ≤ 2 ^ h * 2 ^ l := Nat.mul_le_mul hA hθ
  obtain ⟨M, g, edges, many, isolated⟩ :=
    exists_many_isolated (A := 2 ^ h) (by omega) hθ hj (pow_mul 2 h j ▸ pow_dvd_pow 2 h3) hlow
  obtain ⟨rows, sub, share, close⟩ := exists_range edges (fun x => ∑ s, x.2 s) (n := n * j) (p := 2 ^ h * 2 ^ l - 1)
    (by omega) fun x hx => by
      refine (sum_le_sum (g := fun _ => 2 ^ h * 2 ^ l - 1) fun s _ => ?_).trans ?_
      · have := (isolated x hx).fits s
        omega
      · simpa using Nat.mul_le_mul_right (2 ^ h * 2 ^ l - 1) (Nat.mul_le_mul_right j hn)
  obtain ⟨Line, _, base, direction, weight, few, top⟩ := exists_line_weights hF g
  have hμ (i : Fin M) := sum_exponents (A := 2 ^ h) (by omega) hθ (g i)
  refine ⟨{ Var := Option (Fin (2 * 2 ^ h * j)), Point := Option (Fin (2 * 2 ^ h * j)) → F, Row := rows, Line
            point := fun β => β, base, direction, weight
            A := fun β τ => digitMonomial (2 ^ h * 2 ^ l) τ.1.2 β
            B := fun σ β => digitWeight (2 ^ h * 2 ^ l) (σ.1.2 + exponents (2 ^ h) (2 ^ l) (g σ.1.1)) β },
    fun e he hdvd y t σ τ => ?_, fun σ τ => ?_, ⟨0⟩, by simpa using hn, ?_, ?_, ?_⟩
  · refine Eq.trans (sum_congr rfl fun β _ => mul_assoc _ _ _) ?_
    exact digitCoeff_low_power (μ := fun i => exponents (2 ^ h) (2 ^ l) (g i)) hF hq (pow_add 2 h l).symm (hμ σ.1.1)
      (isolated _ (sub σ.2)) (close _ τ.2 _ σ.2) (hF ▸ he) hdvd _
  · have entry := digitCoeff_sum_monomials (F := F) (μ := fun i => exponents (2 ^ h) (2 ^ l) (g i)) hF hq hμ
      (isolated _ (sub σ.2)) (isolated _ (sub τ.2)) (close _ τ.2 _ σ.2)
    refine Eq.trans ?_ (entry.trans (if_congr ?_ rfl rfl))
    · simp only [← top, digitCoeff, response]
      simp only [mul_sum]
      refine Eq.trans (sum_congr rfl fun y _ => sum_comm) (sum_comm.trans ?_)
      exact sum_congr rfl fun β _ => sum_congr rfl fun y _ => sum_congr rfl fun t _ => by ring
    · exact ⟨fun e => Subtype.ext (Sigma.ext e.1 (heq_of_eq e.2)), by rintro rfl; exact ⟨rfl, rfl⟩⟩
  · refine Fintype.card_fun.trans_le ?_
    rw [Fintype.card_option, Fintype.card_fin, pow_mul 2]
    exact (Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right (by positivity) hn)
  · refine Fintype.card_fun.trans_le (le_trans ?_ (Nat.mul_le_mul_left _ (Fintype.card_coe rows).ge))
    rw [Fintype.card_option, Fintype.card_fin, hF]
    have : 1 ≤ n * j := Nat.mul_pos (by omega) hj
    linarith [Nat.mul_le_mul_right #rows this]
  · exact few.trans (Nat.pow_le_pow_left (by rw [Fintype.card_fin]; omega) _)

end RandomizedEncodings.PowerFilter
