import OneKey.ThreeRounds.Crowded
import OneKey.ThreeRounds.Spread
import OneKey.Numerics

/-!
# Few keys have a chain of length four

Choose one chain for each key that has any. Few keys have more than their share of the halves, few of the chosen chains are
crowded, and few are spread out. So hindsight gains only a logarithmic factor over the `q² / √N` keys that luck would give.
-/

noncomputable section
namespace OneKey.ThreeRounds
open Cryptography Equiv Finset Real

variable {ι K X A : Type} [DecidableEq ι] [Fintype K] [Fintype X] [DecidableEq X] {n q : ℕ}
  {D : QueryAlg (ι × Bool × X) X A}

/-- There are only `2q²` halves, so few keys have more than `√N / 4` of them. -/
theorem Middle.few_wide (w : Middle ι K X) (S : Setting n q D) (ω : World ι X) {V U : Finset X} (hV : #V ≤ q) (hU : #U ≤ q) :
    #{k | √(2 ^ n) / 4 < w.halves (history D ω) V k + w.flip.halves (history D ω) U k} ≤ 8 * peak n q := by
  have markov := (card_nsmul_le_sum {k | √(2 ^ n) / 4 < w.halves (history D ω) V k + w.flip.halves (history D ω) U k} _ _
    fun k hk => (mem_filter.1 hk).2.le).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
  rw [sum_add_distrib, nsmul_eq_mul] at markov
  have left := (w.sum_halves_le S ω V).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hV) q.cast_nonneg)
  have right := (w.flip.sum_halves_le S ω U).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hU) q.cast_nonneg)
  exact le_of_mul_le_mul_right (a := √(2 ^ n)) (by linarith [peak_mul_sqrt n q]) (by positivity)

theorem Middle.few_keys [Fintype ι] [DecidableEq K] (w : Middle ι K X) (S : Setting n q D) (hK : Fintype.card K ≤ 2 ^ n)
    {V U : World ι X → Finset X} (hV : ∀ ω, #(V ω) ≤ q) (hU : ∀ ω, #(U ω) ≤ q) {H : World ι X → Finset K}
    (chain : ∀ ω, ∀ k ∈ H ω, ∃ e e', w.IsChain (history D ω) (V ω) (U ω) k e e') :
    ((unif (World ι X)).ex fun ω => #(H ω)) ≤
      (31 / 20 * entryCost n q + 15) * peak n q + 4006 * (n * q * entryCost n q) := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.1 (S.card ▸ Nat.two_pow_pos n)
  choose! e e' chain using chain
  let usual (ω : World ι X) : Prop := w.Apart n ω ∧ w.flip.Apart n ω
  let F (ω : World ι X) := {k ∈ H ω | usual ω ∧ degree (H ω) (e ω) k ≤ crowd n q ^ 2 ∧
    degree (H ω) (e' ω) k ≤ crowd n q ^ 2 ∧
    w.halves (history D ω) (V ω) k + w.flip.halves (history D ω) (U ω) k ≤ √(2 ^ n) / 4}
  have crowdedLeft := w.flip.few_crowded S hU hV fun ω k hk => (chain ω k hk).flip
  have crowdedRight := w.few_crowded S hV hU chain
  have spread := Middle.few_spread (w := w) S hK hV hU (F := F) (e := e) (e' := e')
    (fun ω => ⟨fun k hk => chain ω k (mem_filter.1 hk).1,
      fun k hk => (degree_mono (filter_subset _ _) _ k).trans (mem_filter.1 hk).2.2.1,
      fun k hk => (degree_mono (filter_subset _ _) _ k).trans (mem_filter.1 hk).2.2.2.1,
      fun k hk => (mem_filter.1 hk).2.2.2.2⟩) fun ω ⟨k, hk⟩ => (mem_filter.1 hk).2.1
  have unusual : 2 ^ n * ((unif (World ι X)).pr fun ω => ¬usual ω) ≤ 1 := by
    have rare := (Law.pr_le_add _ fun ω (h : ¬usual ω) => not_and_or.1 h).trans
      (add_le_add (w.pr_not_apart (S.card ▸ hK) n) (w.flip.pr_not_apart (S.card ▸ hK) n))
    have large : (2 * n ^ 2 * (2 ^ n) ^ 3 : ℝ) ≤ n.factorial := by exact_mod_cast factorial_large (by linarith [S.large])
    calc _ ≤ (2 * 1 ^ 2 * (2 ^ n) ^ 3 : ℝ) / n.factorial :=
          (mul_le_mul_of_nonneg_left rare (by positivity)).trans_eq (by rw [S.card]; push_cast; ring)
      _ ≤ 1 := div_le_one_of_le₀ (le_trans (by gcongr; linarith [S.le_n]) large) (by positivity)
  have cases (ω : World ι X) : #(H ω) ≤ (2 ^ n * if ¬usual ω then 1 else 0) + 8 * peak n q +
      #{k ∈ H ω | crowd n q ^ 2 < degree (H ω) (e ω) k} + #{k ∈ H ω | crowd n q ^ 2 < degree (H ω) (e' ω) k} + #(F ω) := by
    have peak0 := peak_nonneg n q
    by_cases h : usual ω
    · rw [ite_eq_right (not_not.2 h), mul_zero, zero_add]
      refine le_trans ?_ (add_le_add (add_le_add (add_le_add (w.few_wide S ω (hV ω) (hU ω)) le_rfl) le_rfl) le_rfl)
      rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
      refine le_trans (card_le_card fun k hk => ?_) ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
      simp only [F, mem_union, mem_filter, mem_univ, hk, h, true_and, ← not_le]
      tauto
    · rw [ite_eq_left h, mul_one, add_assoc, add_assoc, add_assoc]
      exact le_add_of_le_of_nonneg (by exact_mod_cast (card_le_univ _).trans hK) (by positivity)
  refine (Law.ex_mono _ cases).trans ?_
  rw [Law.ex_add, Law.ex_add, Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
  have : 1 ≤ n * q * entryCost n q :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith [S.le_n]) S.le_q)
      (by linarith [S.le_entryCost])
  linarith

/-! ## The same for words -/

/-- Every link of the word determines the key, and neighbouring letters belong to different permutations. -/
structure IsPlain (w : Word ι K X) : Prop where
  link : ∀ t, Multiplicity (w.link t) 1
  letter : ∀ t, (w.letter t).1 ≠ (w.letter (t + 1)).1

namespace IsPlain

variable {w : Word ι K X} (hw : IsPlain w)

/-- The positions `i, …, i + 3`, seen from the middle. -/
def middle (i : ℕ) : Middle ι K X :=
  ⟨w.letter (i + 1), (w.letter (i + 2)).inv, w.link i, fun k => (w.link (i + 2) k).symm, w.link (i + 1), hw.letter (i + 1),
    hw.link i, (hw.link _).symm, hw.link _⟩

include hw

theorem sum_chains_two (S : Setting n q D) (ω : World ι X) (i : ℕ) :
    ∑ k, (w.chains (history D ω) k i (i + 2) : ℝ) ≤ q ^ 2 := by
  refine le_trans (sum_le_sum fun k _ => Nat.cast_le.2 ?_)
    (((hw.middle i).sum_halves_le S ω (outputs (table (history D ω) (w.letter i)))).trans ?_)
  · refine le_trans (card_le_of_paths (i := i) (j := i + 2) (s := i) (t := i + 1)
      (fun t _ _ => w.isPartialPerm_edges k (consistent_history D ω) t) (by omega) (by omega) fun x hx =>
        (mem_starts.1 hx).imp fun p ⟨path, start⟩ => ⟨path, start, ?_⟩) (card_image_le (f := w.link i k))
    refine mem_image.2 ⟨_, mem_filter.2 ⟨mem_outputs.2 ⟨_, mem_linked.1 (path i le_rfl (by omega))⟩, ?_⟩,
      apply_symm_apply _ _⟩
    exact mem_image.2 ⟨_, mem_linked.1 (path (i + 1) (by omega) (by omega)), ((w.link i k).apply_symm_apply _).symm⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_image_le.trans (S.within.card_table_le ω _))) q.cast_nonneg

variable [Fintype ι]

theorem ex_sum_chains_three (S : Setting n q D) (hK : Fintype.card K ≤ 2 ^ n) (i : ℕ) :
    q * ((unif (World ι X)).ex fun ω => ∑ k, (w.chains (history D ω) k i (i + 3) : ℝ)) ≤ 9 / 500 * (peak n q * 2 ^ n) := by
  refine le_trans (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun ω => ?_) q.cast_nonneg)
    ((hw.middle i).ex_triples_le S hK (V := fun ω => outputs (table (history D ω) (w.letter i)))
      fun ω => card_image_le.trans (S.within.card_table_le ω _))
  rw [← Nat.cast_sum, Nat.cast_le]
  refine sum_le_sum fun k _ => le_trans (card_le_of_paths (i := i) (j := i + 3) (s := i) (t := i + 1)
    (fun t _ _ => w.isPartialPerm_edges k (consistent_history D ω) t) (by omega) (by omega) fun x hx =>
      (mem_starts.1 hx).imp fun p ⟨path, start⟩ => ⟨path, start, ?_⟩) (card_image_le (f := Prod.fst))
  have entry (t : ℕ) (ht : t < 3) := mem_linked.1 (path (i + t) (by omega) (by omega))
  refine mem_image.2 ⟨_, mem_filter.2 ⟨entry 1 (by omega), mem_outputs.2 ⟨_, entry 0 (by omega)⟩, ?_⟩, rfl⟩
  exact mem_image.2 ⟨(_, _), mem_table_inv.2 (entry 2 (by omega)), ((w.link (i + 1) k).apply_symm_apply _).symm⟩

/-- **Few keys have a chain of length four.** -/
theorem few_keys_have_a_chain [DecidableEq K] (S : Setting n q D) (hK : Fintype.card K ≤ 2 ^ n) (i : ℕ) :
    ((unif (World ι X)).ex fun ω => #{k | 0 < w.chains (history D ω) k i (i + 4)}) ≤
      (31 / 20 * entryCost n q + 15) * peak n q + 4006 * (n * q * entryCost n q) := by
  refine (hw.middle i).few_keys S hK (V := fun ω => outputs (table (history D ω) (w.letter i)))
    (U := fun ω => inputs (table (history D ω) (w.letter (i + 3))))
    (fun ω => card_image_le.trans (S.within.card_table_le ω _)) (fun ω => card_image_le.trans (S.within.card_table_le ω _))
    fun ω k hk => ?_
  obtain ⟨x, hx⟩ := card_pos.1 (mem_filter.1 hk).2
  obtain ⟨p, path, -⟩ := mem_starts.1 hx
  have entry (t : ℕ) (ht : t < 4) := mem_linked.1 (path (i + t) (by omega) (by omega))
  exact ⟨_, (_, _), entry 1 (by omega), mem_table_inv.2 (entry 2 (by omega)), mem_outputs.2 ⟨_, entry 0 (by omega)⟩,
    mem_image.2 ⟨_, entry 3 (by omega), ((w.link (i + 2) k).apply_symm_apply _).symm⟩, apply_symm_apply _ _⟩

end IsPlain
end OneKey.ThreeRounds
