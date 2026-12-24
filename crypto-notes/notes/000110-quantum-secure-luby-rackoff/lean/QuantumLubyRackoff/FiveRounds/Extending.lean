import QuantumLubyRackoff.FiveRounds.Good
import QuantumLubyRackoff.FiveRounds.Rematchings

/-! # A new entry is unlikely to make a good database bad (Section 11.2)

Nothing here is quantum. The database `J` and the query are fixed, and then the key and the answer are drawn. -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Finset
variable {G : Type} [Fintype G] [DecidableEq G] {s : Bool} {x : G × G} {J : Finset (Entry G)}
local notation "N" => Fintype.card G

open Classical in
/-- An answer closes a cycle only if its right half d is already in use. -/
theorem card_closing_le (forest : IsForest J) (s : Bool) (x : G × G) :
    #{y | ¬IsForest (insert ((ideal G).entry (s, x) y) J)} ≤ N * #J := by
  refine (card_le_card (t := univ ×ˢ J.image (half !s)) fun y hy => mem_product.2 ⟨mem_univ _, ?_⟩).trans ?_
  · by_contra leaf
    exact (mem_filter.1 hy).2 ((isForest_iff s).2 (((isForest_iff s).1 forest).insert_leaf (by rwa [half, pick_not_entry])))
  · rw [card_product, card_univ]
    exact Nat.mul_le_mul_left _ card_image_le

variable [AddCommGroup G] {k : Key G} {keys : Law (Key G)}

/-- The number λ of exceptional entries. -/
def accidents (k : Key G) (s : Bool) (x : G × G) (J : Finset (Entry G)) : ℕ :=
  #(exceptional (word k s) (word k !s) (half s) (half !s) ((ideal G).entry (s, x) 0) J)

open Classical in
/-- An answer destroys rigidity only if its word c is already in use or allows a rematching. -/
theorem card_loosening_le (good : Good k J) (fresh : ¬Repeats k s x J) :
    #{y | ¬IsRigid k (insert ((ideal G).entry (s, x) y) J)} ≤ (#J + #J * (3 * (accidents k s x J + 1))) * N := by
  obtain ⟨C, few, rigid⟩ :=
    few_rematchings ((isRigid_iff s).1 good.1) ((isForest_iff s).1 good.2) ((ideal G).entry (s, x) 0)
  refine (card_le_card_of_injOn (t := (J.image (word k !s) ∪ C) ×ˢ univ) _ (fun y hy => mem_product.2 ⟨?_, mem_univ _⟩)
    (mix_injective k !s).injOn).trans ?_
  · by_contra out
    rw [mem_union, not_or] at out
    exact (mem_filter.1 hy).2 ((isRigid_iff s).2 (rigid _ (by simp [word]) (by simp [half])
      (by rwa [word, pick_entry, mem_image]) (by rw [word, pick_not_entry]; exact out.1)
      (by rw [word, pick_not_entry]; exact out.2)))
  · rw [card_product, card_univ]
    exact Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add card_image_le few))

open Classical in
/-- The paper's μ(J): the fraction of the answers that make a good database bad, if the query's word a is new. -/
def risk (k : Key G) (s : Bool) (x : G × G) (J : Finset (Entry G)) : ℝ :=
  if Good k J ∧ ¬Repeats k s x J then #{y | ¬Good k (insert ((ideal G).entry (s, x) y) J)} / N ^ 2 else 0

theorem risk_nonneg : 0 ≤ risk k s x J := by
  unfold risk
  split_ifs <;> positivity

theorem risk_le : risk k s x J ≤ (5 * #J + 3 * #J * accidents k s x J) / N := by
  classical
  have pos : (0 : ℝ) < N := mod_cast Fintype.card_pos
  unfold risk
  split_ifs with h
  · have count : #{y | ¬Good k (insert ((ideal G).entry (s, x) y) J)} ≤
        (#J + #J * (3 * (accidents k s x J + 1))) * N + N * #J := by
      refine le_trans (card_le_card fun y hy => ?_)
        ((card_union_le _ _).trans (Nat.add_le_add (card_loosening_le h.1 h.2) (card_closing_le h.1.2 s x)))
      simpa only [mem_union, mem_filter, mem_univ, true_and] using not_and_or.1 (mem_filter.1 hy).2
    refine (div_le_div_of_nonneg_right (Nat.cast_le.2 count) (by positivity)).trans_eq ?_
    push_cast
    field_simp
    ring
  · positivity

variable [Module (ZMod 2) G]

/-- A new query repeats a word a with probability at most m / N. -/
theorem Universal.pr_repeats_le (h : Universal keys) (new : ¬(ideal G).Defined (s, x) J) :
    (keys.pr fun k => Repeats k s x J) ≤ #J / N := by
  refine (keys.pr_exists_mem_le_card_mul J (p := 1 / N) fun e he => (h.pr_mix_eq s (pick s e) x).trans_le ?_).trans_eq
    (mul_one_div _ _)
  rw [ite_eq_right fun same : pick s e = x => new ⟨pick (!s) e, by rwa [← same, entry_pick]⟩]
  split_ifs
  exacts [by positivity, le_rfl]

/-- An accidental link involves two different values of one of the outer functions, so it has probability 1/N. -/
theorem Universal.pr_link_le (h : Universal keys) (s : Bool) (i i' i'' : Entry G) :
    (keys.pr fun k => ¬(half s i' = half s i ∧ half (!s) i'' = half (!s) i) ∧
      word k s i' + word k (!s) i'' = word k s i + word k (!s) i) ≤ 1 / N := by
  have oneSide (s : Bool) (i' i'' : Entry G) (ne : half s i' ≠ half s i) :
      (keys.pr fun k => word k s i' + word k (!s) i'' = word k s i + word k (!s) i) ≤ 1 / N := by
    rw [← h s ne fun f =>
      (pick s i').1 + (pick s i).1 + (pick (!s) i'').1 + (pick (!s) i).1 + f (half (!s) i'') + f (half (!s) i)]
    refine keys.pr_mono fun k => ?_
    simp only [word, mix, half]
    intro link
    linear_combination (norm := cancel_xor) link
  by_cases left : half s i' = half s i
  · by_cases right : half (!s) i'' = half (!s) i
    · simp [left, right]
    · exact (keys.pr_mono fun k link => by rw [Bool.not_not, add_comm, link.2, add_comm]).trans (oneSide (!s) i'' i' right)
  · exact (keys.pr_mono fun k link => link.2).trans (oneSide s i' i'' left)

theorem Universal.ex_accidents_le (h : Universal keys) : (keys.ex fun k => accidents k s x J) ≤ #J ^ 3 / N := by
  refine (keys.ex_card_filter J _).trans_le
    ((sum_le_sum (g := fun _ => (#J * (#J * (1 / N)) : ℝ)) fun i hi => ?_).trans_eq ?_)
  · refine (keys.pr_exists_mem_le_card_mul _ fun i' _ =>
      keys.pr_exists_mem_le_card_mul _ fun i'' _ => h.pr_link_le s i i' i'').trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_insert_le _ _).trans_eq (card_erase_add_one hi))) (by positivity)
  · rw [sum_const, nsmul_eq_mul]
    ring

/-- **Lemma 11.3.** -/
theorem Universal.ex_risk_le (h : Universal keys) :
    (keys.ex fun k => risk k s x J) ≤ (5 * #J + 3 * #J * (#J ^ 3 / N)) / N := by
  refine (keys.ex_mono fun k => risk_le).trans ?_
  rw [Law.ex_div_const, Law.ex_add, Law.ex_const, Law.ex_const_mul]
  gcongr
  exact h.ex_accidents_le

end QuantumLubyRackoff.Five
