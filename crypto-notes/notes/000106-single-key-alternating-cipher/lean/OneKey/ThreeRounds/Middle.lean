import OneKey.ThreeRounds.Triples
import OneKey.Events.SumCapture
import OneKey.Events.Coincidence

/-!
# Chains of length four, seen from the middle

A chain of length four is read from both ends toward its middle link, so that its two halves play the same role. Of the
two outer entries we keep only the values that face inward. They lie in sets `V` and `U` of at most `q` elements, about
which nothing else needs to be known.

        V  --α-->  σ  --γ--  τ  <--β--  U

This file counts the parts of such chains: halves, triples, and triples with given ends.
-/

noncomputable section
namespace OneKey.ThreeRounds
open Cryptography Equiv Finset Real

/-- The two inner letters of a word of length four, with their outputs facing each other, and its three links. -/
structure Middle (ι K X : Type) [Fintype K] [DecidableEq X] where
  σ : Letter ι
  τ : Letter ι
  α : K → Perm X
  β : K → Perm X
  γ : K → Perm X
  distinct : σ.1 ≠ τ.1
  hα : Multiplicity α 1
  hβ : Multiplicity β 1
  hγ : Multiplicity γ 1

variable {ι K X A : Type} [Fintype K] [DecidableEq X]

/-- Two values are linked by at most one key, so the supply of halves is fixed. -/
theorem sum_card_linked_le {ψ : K → Perm X} (hψ : Multiplicity ψ 1) (S T : Finset X) :
    ∑ k, #{x ∈ S | ψ k x ∈ T} ≤ #S * #T := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_le_card_nsmul _ _ _ fun x _ => ?_
  rw [← card_filter]
  exact card_le_card_of_injOn (ψ · x) (fun k hk => by simpa using hk) fun _ _ _ _ => key_eq hψ

namespace Middle

variable (w : Middle ι K X)

/-- The same word, read from the other end. -/
def flip : Middle ι K X := ⟨w.τ, w.σ, w.β, w.α, fun k => (w.γ k).symm, w.distinct.symm, w.hβ, w.hα, w.hγ.symm⟩

/-- At most `n` keys lead from a given right end to a given output of `σ`. -/
def Apart (n : ℕ) (ω : World ι X) : Prop := ∀ u v, #{k | ω.perm w.τ (w.β k u) = w.γ k v} ≤ n

variable [DecidableEq ι]

/-- The known entries `e` and `e'` are the inner entries of a chain for the key `k`. -/
structure IsChain (h : History ι X) (V U : Finset X) (k : K) (e e' : X × X) : Prop where
  left : e ∈ table h w.σ
  right : e' ∈ table h w.τ
  first : (w.α k).symm e.1 ∈ V
  last : (w.β k).symm e'.1 ∈ U
  join : w.γ k e.2 = e'.2

variable {w} in
theorem IsChain.flip {h : History ι X} {V U : Finset X} {k : K} {e e' : X × X} (c : w.IsChain h V U k e e') :
    w.flip.IsChain h U V k e' e :=
  ⟨c.right, c.left, c.last, c.first, (w.γ k).symm_apply_eq.2 c.join.symm⟩

/-- The number of left halves that the key `k` has. -/
def halves (h : History ι X) (V : Finset X) (k : K) : ℕ := #{x ∈ V | w.α k x ∈ inputs (table h w.σ)}

/-- The number of chains without their right end, summed over all keys. -/
def triples (h : History ι X) (V : Finset X) : ℕ := captured w.α w.γ V (table h w.σ) (outputs (table h w.τ))

variable {h past : History ι X}

theorem halves_mono (sub : past ⊆ h) (V : Finset X) (k : K) : w.halves past V k ≤ w.halves h V k :=
  card_le_card (monotone_filter_right _ fun _ _ hx => image_subset_image (table_mono sub) hx)

variable [Fintype X] {n q : ℕ} {D : QueryAlg (ι × Bool × X) X A}

theorem sum_halves_le (S : Setting n q D) (ω : World ι X) (V : Finset X) :
    ∑ k, (w.halves (history D ω) V k : ℝ) ≤ #V * q := by
  exact_mod_cast (sum_card_linked_le w.hα V _).trans
    (Nat.mul_le_mul_left _ (card_image_le.trans (S.within.card_table_le ω w.σ)))

theorem ex_triples_sample {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (V : Finset X) :
    ((sample p V).ex fun S => w.triples h S) = p * w.triples h V := by
  simp only [triples, captured, Nat.cast_sum, Law.ex_sum, mul_sum]
  exact sum_congr rfl fun k _ => ex_count_sample h0 h1 _ _ _

variable [Fintype ι]

/-- By the sum-capture theorem, triples are too scarce to matter. -/
theorem ex_triples_le (S : Setting n q D) (hK : Fintype.card K ≤ 2 ^ n) {V : World ι X → Finset X} (hV : ∀ ω, #(V ω) ≤ q) :
    q * ((unif (World ι X)).ex fun ω => w.triples (history D ω) (V ω)) ≤ 9 / 500 * (peak n q * 2 ^ n) := by
  classical
  have hq := S.le_q
  have hn := S.le_n
  have table_le := S.within.card_table_le
  set bound : ℝ := 4 * q * q * q / (3 * 2 ^ n) + 4 * √(n * q * q * q)
  have rare : ((unif (World ι X)).pr fun ω => bound < w.triples (history D ω) (V ω)) ≤ 2 * 2 ^ n * exp (-2 * n) := by
    refine le_trans (Law.pr_mono _ fun ω lt => ⟨V ω, _, lt_of_le_of_lt ?_ lt⟩)
      (sum_capture S.card S.within w.σ S.four_mul_le w.hα w.hγ)
    have left : (#(V ω) : ℝ) ≤ q := Nat.cast_le.2 (hV ω)
    have right : (#(outputs (table (history D ω) w.τ)) : ℝ) ≤ q := Nat.cast_le.2 (card_image_le.trans (table_le ω _))
    rw [Nat.cast_one, one_mul]
    simp only [bound]
    gcongr
  have tiny : (2 : ℝ) ^ n * 2 ^ n * exp (-2 * n) ≤ 1 := by
    rw [← pow_add, ← exp_zero]
    refine (mul_le_mul_of_nonneg_right (two_pow_le_exp _) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp, Nat.cast_add]
    linarith
  have mean : ((unif (World ι X)).ex fun ω => w.triples (history D ω) (V ω)) ≤ bound + 2 * q := by
    refine (Law.ex_mono _ (ψ := fun ω => bound + 2 ^ n * q * if bound < w.triples (history D ω) (V ω) then 1 else 0)
      fun ω => ?_).trans ?_
    · have always : w.triples (history D ω) (V ω) ≤ 2 ^ n * q :=
        (sum_le_card_nsmul _ _ q fun k _ => (card_filter_le _ _).trans (table_le ω _)).trans (Nat.mul_le_mul_right q hK)
      split_ifs with lt
      · exact le_add_of_nonneg_of_le (by positivity) (by rw [mul_one]; exact_mod_cast always)
      · simpa using lt
    · rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
      have := mul_le_mul_of_nonneg_left rare (by positivity : (0 : ℝ) ≤ 2 ^ n * q)
      nlinarith
  have first : q * (4 * q * q * q / (3 * 2 ^ n)) ≤ peak n q * 2 ^ n / 135 := by
    rw [show (q : ℝ) * (4 * q * q * q / (3 * 2 ^ n)) = 4 / 3 * peak n q ^ 2 by rw [peak_sq]; ring]
    nlinarith [S.small, peak_nonneg n q]
  have second : √(n * q * q * q) ≤ q * √(2 ^ n) / 512 := by
    rw [sqrt_le_left (by positivity), div_pow, mul_pow, sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left S.sparse (sq_nonneg (q : ℝ))]
  have third : 2 * q ≤ √(n * q * q * q) := le_sqrt_of_sq_le (by
    linarith [mul_le_mul_of_nonneg_left (by nlinarith : (4 : ℝ) ≤ n * q) (sq_nonneg (q : ℝ))])
  have rest := mul_le_mul_of_nonneg_left (by linarith : 4 * √(n * q * q * q) + 2 * q ≤ 5 * (q * √(2 ^ n) / 512))
    q.cast_nonneg
  have total := mul_le_mul_of_nonneg_left mean q.cast_nonneg
  have nonneg : 0 ≤ peak n q * 2 ^ n := mul_nonneg (peak_nonneg n q) (by positivity)
  simp only [bound] at total
  linarith [peak_mul_two_pow n q]

omit [DecidableEq ι] in
theorem pr_not_apart (hK : Fintype.card K ≤ Fintype.card X) (n : ℕ) :
    ((unif (World ι X)).pr fun ω => ¬w.Apart n ω) ≤ Fintype.card X * (Fintype.card X * (1 / n.factorial)) := by
  have marginal (E : Perm X → Prop) : ((unif (World ι X)).pr fun ω => E (ω.perm w.τ)) = (unif (Perm X)).pr E := by
    rw [unif_fun]
    obtain ⟨i, _ | _⟩ := w.τ
    · exact (Law.pr_pi_apply (fun _ => unif (Perm X)) i fun ρ : Perm X => E ρ⁻¹).trans (pr_unif_comp law_inv E)
    · exact Law.pr_pi_apply (fun _ => unif (Perm X)) i E
  simp only [Apart, not_forall]
  refine Law.pr_exists_le_card_mul_const _ fun u => Law.pr_exists_le_card_mul_const _ fun v => ?_
  rw [marginal fun ρ => ¬#{k | ρ (w.β k u) = w.γ k v} ≤ n]
  exact (Law.pr_mono _ fun ρ many => by omega).trans (pr_many_coincidences hK le_rfl n (w.β · u) (w.γ · v) (w.hβ u))

end Middle
end OneKey.ThreeRounds
