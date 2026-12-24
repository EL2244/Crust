import OneKey.Events.Codegree
import OneKey.Events.Prediction
import OneKey.Events.SumCapture

/-!
# The ideal world is almost always typical

The three properties hold together, for all subwords of a short word, except with probability `9 n³ / N`.
-/

namespace OneKey.Events
open Cryptography Equiv Finset

theorem two_mul_sq_le_two_pow {n : ℕ} (h : 32 ≤ n) : 2 * (n * n) ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n h ih => rw [pow_succ]; nlinarith

variable {ι K X α : Type} [DecidableEq ι] [Fintype K] [Fintype X] [DecidableEq X]
  {w : Word ι K X} {r n qmax first last : ℕ} {D : QueryAlg (ι × Bool × X) X α} {budget : ι → ℕ}

/-- A chain of length three is a way through its middle entry. -/
theorem sum_count_le_captured [DecidableEq K] (ω : World ι X) (h : History ι X) {U : ℕ → Finset (X × X)} {s : ℕ}
    (sub : U (s + 1) ⊆ table h (w.letter (s + 1))) :
    ∑ k, (w.system ω h).count (Icc s (s + 2)) U k ≤
      captured (w.link s) (w.link (s + 1)) (outputs (U s)) (table h (w.letter (s + 1))) (inputs (U (s + 2))) := by
  refine sum_le_sum fun k _ => card_le_card_of_injOn ((w.system ω h).entry (s + 1)) (fun f hf => ?_) fun f hf g hg => ?_
  · obtain ⟨rfl, inside⟩ := (mem_filter.1 (mem_coe.1 hf)).2
    exact mem_coe.2 (mem_filter.2 ⟨sub (inside _ (mem_Icc.2 (by omega))),
      mem_image.2 ⟨_, inside s (mem_Icc.2 (by omega)), ((w.link s f.1).symm_apply_apply _).symm⟩,
      mem_image.2 ⟨_, inside (s + 2) (mem_Icc.2 (by omega)), rfl⟩⟩)
  · exact (w.system ω h).eq_of_key_of_entry _ f g
      ((mem_filter.1 (mem_coe.1 hf)).2.1.trans (mem_filter.1 (mem_coe.1 hg)).2.1.symm)

variable [Fintype ι]

/-- **Sum-capture** holds with high probability. -/
theorem pr_not_sumCapture [DecidableEq K] (hX : Fintype.card X = 2 ^ n) (hD : Within D budget)
    (few : ∀ i, 4 * budget i ≤ 2 ^ n) (hw : ∀ t, Multiplicity (w.link t) n) (s : ℕ) :
    ((unif (World ι X)).pr fun ω => ¬(w.system ω (history D ω)).SumCapture n (budget (w.letter (s + 1)).1) s) ≤
      2 / 2 ^ n := by
  refine le_trans (Law.pr_mono _ fun ω => ?_) ((sum_capture hX hD (w.letter (s + 1)) (few _) (hw s) (hw (s + 1))).trans ?_)
  · refine not_imp_comm.1 fun none U sub => (Nat.cast_le.2 (sum_count_le_captured ω _ (sub _))).trans ?_
    refine (not_lt.1 fun many => none ⟨_, _, many⟩).trans ?_
    gcongr <;> exact card_image_le
  · have : (2 : ℝ) ^ n ≤ Real.exp n := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le n
    rw [show (-2 * n : ℝ) = -(n + n) by ring, Real.exp_neg, Real.exp_add, ← div_eq_mul_inv]
    calc _ ≤ (2 * 2 ^ n / (2 ^ n * 2 ^ n) : ℝ) := by gcongr
      _ = _ := by field_simp

/-- With high probability, few keys join any two values. -/
theorem pr_exists_many_joining (hr : 1 ≤ r) (hn : 32 ≤ n) (hrn : r ≤ n) (hX : Fintype.card X = 2 ^ n)
    (hK : Fintype.card K ≤ 2 ^ n) (hw : ∀ t, Multiplicity (w.link t) n) {s t : ℕ} (short : t ≤ s + r) :
    ((unif (World ι X)).pr fun ω => ∃ e : X × X, s < t ∧ r * n ^ 2 < #(joining w ω s t e.1 e.2)) ≤ 1 / 2 ^ n := by
  refine (Law.pr_exists_le_card_mul_const _ (p := (1 / 2 ^ 3) ^ n) fun e => ?_).trans_eq ?_
  · by_cases lt : s < t
    · have room : 2 * (r * n) ≤ 2 ^ n := le_trans (by gcongr) (two_mul_sq_le_two_pow hn)
      have large : (32 : ℝ) ≤ r * n := by exact_mod_cast hn.trans (Nat.le_mul_of_pos_left n hr)
      refine (Law.pr_mono _ fun _ => And.right).trans <|
        (pr_many_joining hr (by omega) (hX ▸ hK) (hX ▸ room) hw lt short _ _).trans (pow_le_pow_left₀ (by positivity) ?_ n)
      rw [div_le_iff₀ (by linarith)]
      linarith
    · exact (Law.pr_eq_zero _ fun _ h => lt h.1).trans_le (by positivity)
  · rw [Fintype.card_prod, hX, div_pow, one_pow, ← pow_mul]
    push_cast
    field_simp
    ring

/-- Almost always, the system of chains is typical once a few keys have been given up. -/
theorem pr_not_typical [DecidableEq K] (hr : 1 ≤ r) (hn : 32 ≤ n) (hrn : r + 1 ≤ n) (hX : Fintype.card X = 2 ^ n)
    (hK : Fintype.card K ≤ 2 ^ n) (hD : Within D budget) (hq : ∀ i, budget i ≤ qmax) (few : 4 * qmax ≤ 2 ^ n)
    (hw : ∀ t, Multiplicity (w.link t) n) (short : last ≤ first + r) :
    ((unif (World ι X)).pr fun ω => ¬∃ lost : Finset K, #lost ≤ 8 * (r * n) ^ 3 * qmax ∧
      (w.system ω (history D ω)).Typical lostᶜ r n (fun t => budget (w.letter t).1) first last) ≤ 9 * n ^ 3 / 2 ^ n := by
  let I := Icc first last
  have size : #I ≤ r + 1 := by rw [Nat.card_Icc]; omega
  have few (i : ι) : 4 * budget i ≤ 2 ^ n := (Nat.mul_le_mul_left 4 (hq i)).trans few
  calc _ ≤ (unif (World ι X)).pr fun ω => ∃ s ∈ I, ∃ h ∈ I, ∃ t ∈ I,
        (∃ e : X × X, s < t ∧ r * n ^ 2 < #(joining w ω s t e.1 e.2)) ∨
        ¬(w.system ω (history D ω)).SumCapture n (budget (w.letter (s + 1)).1) s ∨
        ¬(w.system ω (history D ω)).Prediction n s h t := Law.pr_mono _ fun ω => not_imp_comm.1 fun good => by
        simp only [not_exists, not_and, not_or, not_not, not_lt] at good
        have inI {s : ℕ} (h : first ≤ s ∧ s ≤ last) : s ∈ I := mem_Icc.2 h
        have joins (s) (hs : s ∈ I) (t) (ht : t ∈ I) (lt : s < t) (a b : X) : #(joining w ω s t a b) ≤ r * n ^ 2 :=
          (good s hs s hs t ht).1 (a, b) lt
        refine ⟨tangled w ω (history D ω) I, (card_tangled_le (fun σ => (hD.card_table_le ω σ).trans (hq _)) joins).trans ?_,
          { card_known := fun _ => hD.card_table_le ω _
            neighbours := fun s hs ht => codegree_of_joining hs ht fun _ _ => card_joining_succ_le (hw s)
            codegree := fun s t hs lt ht => codegree_of_joining hs ht (joins s (inI (by omega)) t (inI (by omega)) lt)
            sumCapture := fun s hs ht => (good s (inI (by omega)) s (inI (by omega)) s (inI (by omega))).2.1
            prediction := fun s h t _ _ _ _ => (good s (inI (by omega)) h (inI (by omega)) t (inI (by omega))).2.2 }⟩
        calc _ ≤ 2 * r * (2 * r * (qmax * (r * n ^ 3 + r * n ^ 3))) := by gcongr <;> omega
          _ = _ := by ring
    _ ≤ #I * (#I * (#I * (1 / 2 ^ n + (2 / 2 ^ n + 6 / (2 ^ n) ^ 3)))) := by
        refine Law.pr_exists_mem_le_card_mul _ _ fun s hs => Law.pr_exists_mem_le_card_mul _ _ fun h hh =>
          Law.pr_exists_mem_le_card_mul _ _ fun t ht => ?_
        rw [mem_Icc] at hs hh ht
        have positions : Ico s h ∪ Ioc h t ⊆ I := fun i hi => mem_Icc.2 (by rw [mem_union, mem_Ico, mem_Ioc] at hi; omega)
        exact (Law.pr_or_le _ _ _).trans <| add_le_add (pr_exists_many_joining hr hn (by omega) hX hK hw (by omega)) <|
          (Law.pr_or_le _ _ _).trans <| add_le_add (pr_not_sumCapture hX hD few hw s) <|
          pr_not_prediction w hX hK hD few ((card_le_card positions).trans (size.trans (hrn.trans Nat.lt_two_pow_self.le)))
    _ ≤ n * (n * (n * (1 / 2 ^ n + (2 / 2 ^ n + 6 / 2 ^ n)))) := by
        have := size.trans hrn
        have : (2 : ℝ) ^ n ≤ (2 ^ n) ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero (2 ^ n)
        gcongr
    _ = _ := by ring

end OneKey.Events
