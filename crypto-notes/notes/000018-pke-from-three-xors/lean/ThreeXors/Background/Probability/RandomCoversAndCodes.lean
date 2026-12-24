import Foundations.Prob.Hits
import Foundations.Prob.Independent
import Foundations.Extra

/-! # Covering all demands, and sets with small intersections

The first result is a form of the covering lemma, Lemma 12.14 (`rare_not_cover`). The second is a greedy code over 16
symbols, which gives 4^u sets of size 2u, any two of which share fewer than u elements (`exists_sets_inter_lt`). The
formal proof uses it where Section 18.5 has a binary code. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Node

open Finset

section
variable {ι Ω Task : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] [Fintype Task] {serves : Ω → Task → Prop} {Q T : ℕ}
  (hQ : 0 < Q) (h : ∀ t, 1 / (Q : ℝ) ≤ (unif Ω).pr fun ω => serves ω t) (hT : Fintype.card Task ≤ 2 ^ T)
  (hι : 2 * Q * (T + 1) ≤ Fintype.card ι)
include hQ h hT hι

/-- A form of Lemma 12.14. If each of at most 2^T demands (`Task`) is satisfied by a fraction 1/Q of Ω, then with
probability at least 1/2 every demand is satisfied by some entry of a uniform list of 2Q(T + 1) elements. -/
theorem rare_not_cover : Rare 1 fun e : ι → Ω => ¬∀ t, ∃ i, serves (e i) t := by
  classical
  have missed (t : Task) : Rare (1 + T) fun e : ι → Ω => #{i | serves (e i) t} ≤ 0 :=
    rare_card_le hQ (h t) (by rwa [add_zero, add_comm 1 T])
  refine (Rare.exists_mem univ hT fun t _ => missed t).mono fun e he => ?_
  push Not at he
  exact he.imp fun t none => ⟨mem_univ t, by simp [none]⟩

end

/-- Among at most 2u independent events of probability at most 1/16 each, u or more occur with probability at most
4^(−u). This is a case of Lemma 12.13(e). -/
theorem pr_le_card_filter_le {ι : Type} [Finite ι] {Ω : ι → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {E : ∀ i, Ω i → Prop} [∀ i, DecidablePred (E i)] {s : Finset ι} {u : ℕ} (hs : #s ≤ 2 * u)
    (hE : ∀ i ∈ s, (unif (Ω i)).pr (E i) ≤ 1 / 16) :
    ((unif (∀ i, Ω i)).pr fun ω => u ≤ #{i ∈ s | E i (ω i)}) ≤ 1 / 4 ^ u := by
  calc _ ≤ (unif (∀ i, Ω i)).pr fun ω => ∃ t : s.powersetCard u, ∀ i ∈ t.1, E i (ω i) := by
        refine Law.pr_mono _ fun ω hω => ?_
        obtain ⟨t, ht, card⟩ := exists_subset_card_eq hω
        exact ⟨⟨t, mem_powersetCard.2 ⟨ht.trans (filter_subset _ _), card⟩⟩, fun i hi => (mem_filter.1 (ht hi)).2⟩
    _ ≤ Fintype.card (s.powersetCard u) * (1 / 16) ^ u := by
        refine Law.pr_exists_le_card_mul_const _ fun ⟨t, ht⟩ => ?_
        obtain ⟨sub, rfl⟩ := mem_powersetCard.1 ht
        rw [pr_unif_forall_mem, ← prod_const]
        exact prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun i hi => hE i (sub hi)
    _ ≤ 2 ^ (2 * u) * (1 / 16) ^ u := by
        rw [Fintype.card_coe, card_powersetCard]
        gcongr
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hs)
    _ = 1 / 4 ^ u := by
        rw [pow_mul, ← mul_pow, ← one_div_pow]
        norm_num

/-- A greedily chosen code: at most `4 ^ u` words of length `2 u`, each pair of which agrees in fewer than
`u` positions. -/
theorem exists_words_agree_lt {L : Type} {u : ℕ} (s : Finset L) (h : #s ≤ 4 ^ u) :
    ∃ w : L → Fin (2 * u) → Fin 16, ∀ l ∈ s, ∀ l' ∈ s, l ≠ l' → #{i | w l i = w l' i} < u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha] at h
    obtain ⟨w, hw⟩ := ih (by omega)
    -- A random word is too close to a given one with probability at most 4^(−u), and there are fewer than 4^u words so
    -- far. So some word is far from all of them.
    have close (l : s) : ((unif (Fin (2 * u) → Fin 16)).pr fun ω => u ≤ #{i | ω i = w l i}) ≤ 1 / 4 ^ u :=
      pr_le_card_filter_le (E := fun i c => c = w l i) (by simp) fun i _ => by simp [pr_unif_eq]
    obtain ⟨ω, hω⟩ := Law.exists_forall_not _ ((sum_le_card_nsmul _ _ _ fun l _ => close l).trans_lt (by
      rw [nsmul_eq_mul, mul_one_div, div_lt_one (by positivity), card_univ, Fintype.card_coe]
      exact_mod_cast h))
    have old {l : L} (hl : l ∈ s) : Function.update w a ω l = w l :=
      Function.update_of_ne (ne_of_mem_of_not_mem hl ha) _ _
    refine ⟨Function.update w a ω, fun l hl l' hl' ne => ?_⟩
    rw [mem_insert] at hl hl'
    obtain rfl | hl := hl <;> obtain rfl | hl' := hl'
    · exact absurd rfl ne
    · simpa [old hl'] using hω ⟨l', hl'⟩
    · simpa [old hl, eq_comm] using hω ⟨l, hl⟩
    · simpa [old hl, old hl'] using hw l hl l' hl' ne

/-- The graphs of the words of a code are sets with `2 u` elements, any two sharing fewer than `u` elements. -/
theorem exists_sets_inter_lt {L : Type} [Fintype L] {u : ℕ} (h : Fintype.card L ≤ 4 ^ u) :
    ∃ R : L → Finset (Fin (2 * u) × Fin 16), (∀ l, #(R l) = 2 * u) ∧ ∀ l l', l ≠ l' → #(R l ∩ R l') < u := by
  obtain ⟨w, hw⟩ := exists_words_agree_lt (univ : Finset L) h
  have graph (l : L) : Function.Injective fun i => (i, w l i) := fun _ _ e => congrArg Prod.fst e
  refine ⟨fun l => univ.image fun i => (i, w l i), fun l => by simp [card_image_of_injective _ (graph l)],
    fun l l' ne => lt_of_eq_of_lt ?_ (hw l (mem_univ l) l' (mem_univ l') ne)⟩
  rw [← card_image_of_injective _ (graph l)]
  congr 1
  ext ⟨i, c⟩
  simp only [mem_inter, mem_image, mem_univ, true_and, Prod.mk.injEq, mem_filter]
  grind

end Pke.BiasedNoise.Node
