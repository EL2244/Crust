import Shared.Complexity.Math.F2
import Shared.Probability.Basic

/-!
# Replacing factors by their leading terms

Step 2 of Lemma 17.5. The factors of index `a` depend only on the key bits `x a, x (a + 1), …`, and are affine in `x a`.
Some product of them has an odd sum at least as often as some product of their leading terms does. The paper counts the
monomials outside an ideal of leading terms. We replace the factors one index at a time, and pair each key with the key
in which that bit is flipped.
-/

namespace CipherToDecoding.LowerBound
open Complexity Finset

variable {I K Λ : Type} [Fintype I] [AddCommGroup K] {J : ℕ}

/-! ## One key bit -/

/-- Two probabilities can be compared on each pair `k`, `k + Δ`. -/
theorem pr_le_of_pairs [Finite K] (Δ : K) {G G' : K → Prop} (some : ∀ k, G k ∨ G (k + Δ) → G' k ∨ G' (k + Δ))
    (both : ∀ k, G k ∧ G (k + Δ) → G' k ∧ G' (k + Δ)) : (unif K).pr G ≤ (unif K).pr G' := by
  have pair (G : K → Prop) : 2 * (unif K).pr G =
      ((unif K).pr fun k => G k ∨ G (k + Δ)) + (unif K).pr fun k => G k ∧ G (k + Δ) := by
    rw [Law.pr_or_add_pr_and, pr_unif_comp (law_add_right Δ) G, two_mul]
  refine le_of_mul_le_mul_left ?_ two_pos
  rw [pair, pair]
  exact add_le_add (Law.pr_mono _ some) (Law.pr_mono _ both)

/-- `g` is the leading term of `f` in the key bit `x`, which is flipped by adding `Δ`. Either `f` ignores that bit and
`g` is `f`, or `g` is `x` times the derivative `β` of `f`. -/
def IsLeadingTerm (Δ : K) (x f g : K → F2) : Prop :=
  (∀ k, f (k + Δ) = f k ∧ g k = f k) ∨ ∃ β : K → F2, ∀ k, β (k + Δ) = β k ∧ f (k + Δ) = f k + β k ∧ g k = x k * β k

/-- Some function of a family is 1 at least as often as some leading term is. -/
theorem pr_exists_leadingTerm_le [Finite K] {T : Type} {Δ : K} {x : K → F2} {f g : T → K → F2}
    (flip : ∀ k, x (k + Δ) = x k + 1) (leading : ∀ t, IsLeadingTerm Δ x (f t) (g t)) :
    ((unif K).pr fun k => ∃ t, g t k = 1) ≤ (unif K).pr fun k => ∃ t, f t k = 1 := by
  refine pr_le_of_pairs Δ (fun k some => ?_) fun k both => ?_
  · -- a function with a non-zero derivative is 1 at one of the two keys
    obtain ⟨t, odd⟩ := exists_or.2 some
    refine exists_or.1 ⟨t, ?_⟩
    rcases leading t with h | ⟨β, h⟩ <;> simp only [h] at odd ⊢
    · exact odd
    · exact (by decide : ∀ a a' β v : F2, a * β = 1 ∨ a' * β = 1 → v = 1 ∨ v + β = 1) _ _ _ _ odd
  · -- the bit is zero at one of the two keys, and a leading term that is 1 there ignores the bit
    have ignores {k t} (zero : x k = 0) (odd : g t k = 1) : ∀ k, f t (k + Δ) = f t k ∧ g t k = f t k :=
      (leading t).resolve_right fun ⟨β, h⟩ => by simp [h, zero] at odd
    rcases F2.eq_zero_or_one (x k) with hx | hx
    · obtain ⟨t, odd⟩ := both.1
      have h := ignores hx odd
      refine ⟨⟨t, ?_⟩, t, ?_⟩ <;> simpa only [h] using odd
    · obtain ⟨t, odd⟩ := both.2
      have h := ignores (by rw [flip, hx, CharTwo.add_self_eq_zero]) odd
      refine ⟨⟨t, ?_⟩, t, ?_⟩ <;> simpa only [h] using odd

/-- In a sum of products of which only the factor `c` depends on the bit, the leading term comes from that factor. -/
theorem isLeadingTerm_sum_prod {Δ : K} {x : K → F2} {u v : K → Fin J → I → F2} {coeff : K → I → F2} {c : Fin J}
    (others : ∀ a ≠ c, ∀ k s, u (k + Δ) a s = u k a s ∧ v k a s = u k a s)
    (factor : ∀ k s, coeff (k + Δ) s = coeff k s ∧ u (k + Δ) c s = u k c s + coeff k s ∧ v k c s = x k * coeff k s)
    (w : I → F2) (A : Finset (Fin J)) :
    IsLeadingTerm Δ x (fun k => ∑ s, w s * ∏ a ∈ A, u k a s) fun k => ∑ s, w s * ∏ a ∈ A, v k a s := by
  have rest {A : Finset (Fin J)} (hA : c ∉ A) (k s) :
      ∏ a ∈ A, u (k + Δ) a s = ∏ a ∈ A, u k a s ∧ ∏ a ∈ A, v k a s = ∏ a ∈ A, u k a s :=
    ⟨prod_congr rfl fun a ha => (others a (ne_of_mem_of_not_mem ha hA) k s).1,
      prod_congr rfl fun a ha => (others a (ne_of_mem_of_not_mem ha hA) k s).2⟩
  by_cases hA : c ∈ A
  · refine .inr ⟨fun k => ∑ s, w s * (coeff k s * ∏ a ∈ A.erase c, u k a s), fun k => ?_⟩
    simp only [← mul_prod_erase A _ hA, rest (notMem_erase c A), factor, mul_sum, ← sum_add_distrib, true_and]
    constructor <;> exact sum_congr rfl fun s _ => by ring
  · exact .inl fun k => by simp only [rest hA, and_self]

/-! ## All the key bits -/

/-- Some product of at most `d` factors `v a (l a)`, with different indices `a`, has an odd sum over the texts that
`w` selects. -/
def OddProduct (w : I → F2) (d : ℕ) (v : Fin J → Λ → I → F2) : Prop :=
  ∃ (A : Finset (Fin J)) (l : Fin J → Λ), #A ≤ d ∧ ∑ s, w s * ∏ a ∈ A, v a (l a) s = 1

theorem oddProduct_iff {w : I → F2} {d : ℕ} {v : Fin J → Λ → I → F2} : OddProduct w d v ↔
    ∃ t : {A : Finset (Fin J) // #A ≤ d} × (Fin J → Λ), ∑ s, w s * ∏ a ∈ t.1.val, v a (t.2 a) s = 1 :=
  ⟨fun ⟨A, l, small, odd⟩ => ⟨(⟨A, small⟩, l), odd⟩, fun ⟨t, odd⟩ => ⟨t.1, t.2, t.1.2, odd⟩⟩

/-- **Step 2 of Lemma 17.5.** Adding `flip c` to the key flips its bit `x c`. This changes the factors `u` of index `c`
by their leading coefficients, and leaves alone the factors of higher index and all the coefficients. -/
theorem pr_oddProduct_leading_le [Finite K] (w : I → F2) (d : ℕ) (flip : Fin J → K) (x : K → Fin J → F2)
    (u coeff : K → Fin J → Λ → I → F2) (flip_x : ∀ k c a, x (k + flip c) a = x k a + if a = c then 1 else 0)
    (flip_coeff : ∀ k c a l s, coeff (k + flip c) a l s = coeff k a l s)
    (flip_u : ∀ k c a l s, c ≤ a → u (k + flip c) a l s = u k a l s + if a = c then coeff k a l s else 0) :
    ((unif K).pr fun k => OddProduct w d fun a l s => x k a * coeff k a l s) ≤
      (unif K).pr fun k => OddProduct w d (u k) := by
  let mixed (c : ℕ) (k : K) (a : Fin J) (l : Λ) (s : I) : F2 := if a.val < c then x k a * coeff k a l s else u k a l s
  have step (c : Fin J) : ((unif K).pr fun k => OddProduct w d (mixed (c + 1) k)) ≤
      (unif K).pr fun k => OddProduct w d (mixed c k) := by
    simp only [oddProduct_iff]
    refine pr_exists_leadingTerm_le (Δ := flip c) (x := (x · c)) (fun k => by rw [flip_x, ite_eq_left rfl]) fun t =>
      isLeadingTerm_sum_prod (c := c) (coeff := fun k => coeff k c (t.2 c)) (u := fun k a => mixed c k a (t.2 a))
        (v := fun k a => mixed (c + 1) k a (t.2 a)) (fun a ne k s => ⟨?_, ?_⟩) (fun k s => ?_) w t.1
    · simp only [mixed]
      split_ifs with lt
      · rw [flip_x, flip_coeff, ite_eq_right ne, add_zero]
      · rw [flip_u _ _ _ _ _ (not_lt.1 lt), ite_eq_right ne, add_zero]
    · exact if_congr (by omega) rfl rfl
    · simp [mixed, flip_coeff, flip_u _ _ _ _ _ le_rfl]
  have all (c : ℕ) (hc : c ≤ J) :
      ((unif K).pr fun k => OddProduct w d (mixed c k)) ≤ (unif K).pr fun k => OddProduct w d (u k) := by
    induction c with
    | zero => exact le_rfl
    | succ c ih => exact (step ⟨c, hc⟩).trans (ih (by omega))
  simpa only [mixed, Fin.is_lt, ite_true] using all J le_rfl

end CipherToDecoding.LowerBound
