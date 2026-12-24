import DegreeFalls.Guessing.Asymptotic.Parameters
import DegreeFalls.Guessing.UnionBound

/-!
# The parameters of Theorem 9.3

Here there is so much room that the marked variables need not help at all: the forms have the strongest property,
`Reg(a, a; b, b)`, in every bidegree of total degree at most `Kr / (3M)` and after any `θ` variables are guessed.
-/

namespace DegreeFalls.MinRank
open Finset

variable {M K r θ D : ℕ} {f : Bilinears M K r}

/-- The demand for `Reg(a, a; b, b)` after any `θ` variables are guessed. -/
def Case.strongest (θ a b : ℕ) : Case := { w := θ, x := θ, y := θ, k := a, a := a, l := b, b := b }

theorem Case.strongest_holds_of_le {a b b' : ℕ} (holds : (strongest θ a b).Holds f) (le : b' ≤ b) :
    (strongest θ a b').Holds f := by
  rintro X X' Y Y' subX subY freeX freeY marksX (zero | marksY)
  · exact .of_zero (.inr zero)
  · exact (holds subX subY freeX freeY marksX (.inr marksY)).of_le (min_le_left a a) le_rfl (min_le_of_left_le le) le

/-- The forms meet that demand in every bidegree of total degree at most `D`. -/
def StronglyRegular (θ D : ℕ) (f : Bilinears M K r) : Prop := ∀ a b, a + b ≤ D → (Case.strongest θ a b).Holds f

theorem StronglyRegular.reg (regular : StronglyRegular θ D f) {X X' : Finset (Fin K)} {Y Y' : Finset (Fin r)}
    (subX : X' ⊆ X) (subY : Y' ⊆ Y) (few : K + r ≤ #X' + #Y' + θ) {k a l b : ℕ} (low : a + b ≤ D) :
    Reg f X X' Y Y' k a l b := by
  have := card_le_card subX
  have := card_le_card subY
  have := card_finset_fin_le X'
  have := card_finset_fin_le Y'
  refine Reg.of_le (regular a b low subX subY ?_ ?_ ?_ ?_) (min_le_right k a) le_rfl (min_le_right l b) le_rfl
  all_goals simp only [Case.strongest]; omega

theorem StronglyRegular.withstandsGuessing (regular : StronglyRegular θ D f)
    (low : ∀ w ≤ θ, ∀ a b, (a, b) ∈ cheap K r θ w → a + b ≤ D) : WithstandsGuessing θ f := by
  intro w w' X X' Y Y' hw hw' subX subY _ few a b mem
  have total := low w (by omega) a b mem
  have beyond {i j : ℕ} (high : D < i + j) : (i, j) ∉ cheap K r θ w' := fun mem => (low w' hw'.le i j mem).not_gt high
  have reg {k a l b : ℕ} : a + b ≤ D → Reg f X X' Y Y' k a l b := regular.reg subX subY (by omega)
  exact ⟨0, D + 1, a.zero_le, beyond (by omega), reg total, by simp,
    fun j _ _ => ⟨D + 1, beyond (by omega), reg (by omega)⟩⟩

/-- The union bound costs `O(K + r + b²)` spare forms. -/
theorem Case.weight_le (c : Case) (K r : ℕ) (pos : 0 < c.b) :
    c.weight K r ≤ 2 ^ (K + K + (r + r) + (2 + c.k + c.l + K + (c.b ^ 2 + r))) := by
  have choices_le (n w x k : ℕ) : numChoices n w x k ≤ 2 ^ n * 2 ^ n :=
    Nat.mul_le_mul (n.choose_le_two_pow _) ((Nat.choose_le_choose _ (n.sub_le w)).trans (n.choose_le_two_pow _))
  calc c.weight K r ≤ 2 ^ K * 2 ^ K * (2 ^ r * 2 ^ r) * (4 * 2 ^ c.k * 2 ^ c.l * 2 ^ K * 2 ^ (c.b ^ 2 + r)) := by
        rw [Case.weight, minorsSize]
        gcongr ?_ * ?_ * (?_ * ?_ * ?_ * ?_ * ?_)
        exacts [choices_le .., choices_le .., by norm_num, Nat.lt_two_pow_self, Nat.lt_two_pow_self,
          (monomialsUpTo_mono (K.sub_le _) le_rfl).trans (monomialsUpTo_le_two_pow _ _),
          (Nat.pow_le_pow_left (by omega) _).trans (add_one_pow_le_two_pow r pos)]
    _ = _ := by ring

theorem InRange.hasMargin (h : InRange M K r) {a b : ℕ} (ha : a ≤ topDegree M K r)
    (sum : a + b = topDegree M K r + topDegree M K r / 1000) :
    (Case.strongest (costExponent M K r) a b).HasMargin M K r (K + topDegree M K r) := by
  have := h.large_topDegree
  refine ⟨M / 50, ?_, by have := h.overdetermined; have := h.pos; omega, ?_⟩
  · refine (Nat.mul_le_mul_right _ (Case.weight_le _ K r (show 0 < b by omega))).trans ?_
    rw [← pow_add]
    refine Nat.pow_le_pow_right two_pos ?_
    have : b ^ 2 ≤ 4 * topDegree M K r ^ 2 := by
      linarith [Nat.pow_le_pow_left (show b ≤ 2 * topDegree M K r by omega) 2]
    have := Nat.le_self_pow two_ne_zero (topDegree M K r)
    have := h.sq_topDegree_le
    have := h.few_matrices
    have := h.small_rank
    simp only [Case.strongest]
    omega
  · simpa [Case.strongest, unmarked] using h.sufficient ha sum

/-- **Proposition 11.2 for the parameters of Theorem 9.3,** in terms of regularity. -/
theorem InRange.pr_not_stronglyRegular_le (h : InRange M K r) :
    (unif (Bilinears M K r)).pr (fun f => ¬ StronglyRegular (costExponent M K r) (topDegree M K r) f) ≤ 1 / 2 ^ K := by
  let D := topDegree M K r
  let cases := (List.range (D + 1)).map fun a => Case.strongest (costExponent M K r) a (D + D / 1000 - a)
  refine le_trans (Law.pr_mono _ fun f => mt fun all a b (low : a + b ≤ D) => ?_)
    (pr_not_all_hold_le (cases := cases) (e := D) ?_ (List.forall_mem_map.2 fun a ha => ?_))
  · exact Case.strongest_holds_of_le (all _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))) (by omega)
  · rw [List.length_map, List.length_range]
    exact Nat.lt_two_pow_self
  · have : a ≤ D := Nat.le_of_lt_succ (List.mem_range.1 ha)
    exact h.hasMargin this (show _ = D + D / 1000 by omega)

end DegreeFalls.MinRank
