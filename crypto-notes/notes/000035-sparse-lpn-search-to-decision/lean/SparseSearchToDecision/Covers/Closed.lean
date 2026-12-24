import Shared.Probability.Coupling
import SparseSearchToDecision.Covers.Basic

/-!
# Closed families are rare (Lemma 4.3)

In a closed family, at least half of the marked entries are *old*: they lie in `V` or repeat another entry. Each old
entry is a coincidence of probability at most `B / n`.

The paper reveals the entries one at a time. Here a random tuple is first compared with one whose entries are
independent. This treats both models at once, at the cost of a factor 2 for each tuple.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset Function

variable {ι : Type} {n k : ℕ}

/-! ## Old entries -/

section OldEntries
variable {J : Type} [Fintype J] [DecidableEq J] {V : Finset (Fin n)}

/-- Each entry of `a` in `old` lies in `V`, or repeats an entry outside `old`. -/
def AreOld (V : Finset (Fin n)) (old : Finset J) (a : J → Fin n) : Prop := ∀ j ∈ old, a j ∈ V ∪ oldᶜ.image a

/-- If every marked entry outside `V` has a partner, then at least half of the marked entries are old. -/
theorem exists_areOld {marked : Finset J} {a : J → Fin n}
    (partner : ∀ j ∈ marked, a j ∉ V → ∃ j' ∈ marked, a j' = a j ∧ j' ≠ j) :
    ∃ old : Finset J, #marked ≤ 2 * #old ∧ AreOld V old a := by
  let outside := {j ∈ marked | a j ∉ V}
  have twice : 2 * #(outside.image a) ≤ #marked := by
    refine (mul_card_image_le_card _ _ fun v hv => ?_).trans (card_filter_le _ _)
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
    obtain ⟨is_marked, not_in_V⟩ := mem_filter.1 hj
    obtain ⟨j', hj', same, other⟩ := partner j is_marked not_in_V
    exact one_lt_card.2 ⟨j', by simp [outside, hj', same, not_in_V], j, mem_filter.2 ⟨hj, rfl⟩, other⟩
  -- Each position outside `V` gets one new entry, and all other marked entries are old.
  choose first _ holds using fun v : outside.image a => mem_image.1 v.2
  refine ⟨marked \ univ.image first, ?_, fun j hj => mem_union.2 (or_iff_not_imp_left.2 fun not_in_V => ?_)⟩
  · have few_new : #(univ.image first) ≤ #(outside.image a) := card_image_le.trans_eq (Fintype.card_coe _)
    have split := card_le_card_sdiff_add_card (s := marked) (t := univ.image first)
    omega
  · have occurs : a j ∈ outside.image a := mem_image_of_mem a (mem_filter.2 ⟨(mem_sdiff.1 hj).1, not_in_V⟩)
    refine mem_image.2 ⟨first ⟨a j, occurs⟩, mem_compl.2 fun old => ?_, holds _⟩
    exact (mem_sdiff.1 old).2 (mem_image_of_mem _ (mem_univ _))

/-- Given the other entries, independent uniform entries are old independently and rarely. -/
theorem pr_areOld_le [NeZero n] {B : ℕ} (few : #V + Fintype.card J ≤ B) (old : Finset J) :
    ((unif (Fin n)).iid J).pr (AreOld V old) ≤ (B / n) ^ #old := by
  rw [← ex_ind, ex_resample _ old]
  refine Law.ex_le_const _ fun a => ?_
  have others (fresh : J → Fin n) : oldᶜ.image (old.piecewise fresh a) = oldᶜ.image a :=
    image_congr fun j hj => piecewise_eq_of_notMem _ _ _ (mem_compl.1 hj)
  have size : #(V ∪ oldᶜ.image a) ≤ B :=
    (card_union_le _ _).trans ((Nat.add_le_add_left (card_image_le.trans (card_le_univ _)) _).trans few)
  calc _ = ((unif (Fin n)).iid J).pr fun fresh => ∀ j ∈ old, fresh j ∈ V ∪ oldᶜ.image a :=
        Law.pr_congr _ (E := fun fresh => AreOld V old (old.piecewise fresh a)) fun fresh =>
          forall₂_congr fun j hj => by rw [others, piecewise_eq_of_mem _ _ _ hj]
    _ = (#(V ∪ oldᶜ.image a) / n : ℝ) ^ #old := by
        rw [Law.pr_pi_forall_mem _ old fun _ v => v ∈ V ∪ oldᶜ.image a, prod_const, pr_unif_mem, Fintype.card_fin]
    _ ≤ (B / n) ^ #old :=
        pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) n.cast_nonneg)
          (div_le_div_of_nonneg_right (Nat.cast_le.2 size) n.cast_nonneg) _

end OldEntries

/-- The entries of the tuples in `I`, as one family. -/
def entriesIn (I : Finset ι) (A : ι → Tuple n k) (j : I × Fin k) : Fin n := A j.1 j.2

/-- A closed family has at least `t / 2` old entries for each tuple. -/
theorem ClosedOver.exists_old [DecidableEq ι] {t : ℕ} {V : Finset (Fin n)} {A : ι → Tuple n k} {I : Finset ι}
    (h : ClosedOver t V A I) : ∃ old : Finset (I × Fin k), t * #I ≤ 2 * #old ∧ AreOld V old (entriesIn I A) := by
  obtain ⟨marked, many, not_once⟩ := h
  obtain ⟨old, half, are_old⟩ := exists_areOld (V := V) (a := entriesIn I A) (marked := {j | j.2 ∈ marked j.1})
    fun j hj outside => by
      obtain ⟨i, hi, e, he, same, other⟩ :=
        timesMarked_ne_one_iff.1 (not_once _ outside) j.1 j.1.2 j.2 (mem_filter.1 hj).2 rfl
      exact ⟨(⟨i, hi⟩, e), mem_filter.2 ⟨mem_univ _, he⟩, same, fun eq => other (by rw [← eq])⟩
  refine ⟨old, le_trans ?_ half, are_old⟩
  calc t * #I = ∑ _i : I, t := by simp [mul_comm]
    _ ≤ ∑ i : I, #(marked i) := sum_le_sum fun i _ => many i i.2
    _ = #{j : I × Fin k | j.2 ∈ marked j.1} := by
        rw [card_filter, Fintype.sum_prod_type]
        simp

/-- An event about the tuples in `I` is at most `2 ^ #I` times as likely as it is for independent entries. -/
theorem pr_entriesIn_le [Finite ι] [NeZero n] (model : Positions) (large : 2 * k ^ 2 ≤ n) (I : Finset ι)
    (E : (I × Fin k → Fin n) → Prop) :
    (((model.tuple n k).iid ι).pr fun A => E (entriesIn I A)) ≤ 2 ^ #I * ((unif (Fin n)).iid (I × Fin k)).pr E := by
  have restrict := Law.pi_map_comp (fun _ : ι => model.tuple n k) (Subtype.val_injective (p := (· ∈ I)))
  have compare (A : I → Tuple n k) :
      ((model.tuple n k).iid I).mass A ≤ 2 ^ #I * (((unif (Fin n)).iid (Fin k)).iid I).mass A :=
    calc _ = ∏ i, (model.tuple n k).mass (A i) := Law.mass_pi _ _
      _ ≤ ∏ _i : I, (2 / n ^ k : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => Law.mass_nonneg _ _) fun _ _ => model.mass_tuple_le large _
      _ = _ := by simp [Law.mass_pi, mass_unif, div_eq_mul_inv, mul_pow]
  calc _ = ((model.tuple n k).iid I).pr fun A => E (uncurry A) := congrArg (·.pr fun A => E (uncurry A)) restrict
    _ ≤ 2 ^ #I * (((unif (Fin n)).iid (Fin k)).iid I).pr fun A => E (uncurry A) :=
        Law.pr_le_mul_pr_of_mass_le compare _
    _ = _ := congrArg (2 ^ #I * ·.pr E) (Law.pi_uncurry fun _ : I × Fin k => unif (Fin n)).symm

/-! ## The bound -/

/-- The factor that each tuple contributes in Lemma 4.3, when at most `B` positions are in play. For `B = 2 k L` this
is the paper's `q`, up to a constant factor. -/
def closedBound (k t n B : ℕ) : ℝ := 2 ^ (k + 1) * √(B / n) ^ t

theorem closedBound_nonneg (k t n B : ℕ) : 0 ≤ closedBound k t n B := by
  rw [closedBound]
  positivity

theorem closedBound_sq (k t n B : ℕ) : closedBound k t n B ^ 2 = 4 ^ (k + 1) * B ^ t / n ^ t := by
  rw [closedBound, mul_pow, pow_right_comm, pow_right_comm _ t, Real.sq_sqrt (by positivity), div_pow, mul_div_assoc]
  norm_num

/-- **Lemma 4.3.** A family of independent random tuples is rarely closed. -/
theorem pr_closedOver_le [Finite ι] [NeZero n] (model : Positions) (large : 2 * k ^ 2 ≤ n) (t : ℕ) {B : ℕ}
    {V : Finset (Fin n)} {I : Finset ι} (few : #V + k * #I ≤ B) :
    (((model.tuple n k).iid ι).pr fun A => ClosedOver t V A I) ≤ closedBound k t n B ^ #I := by
  classical
  obtain crowded | roomy := le_total 1 √(B / n)
  · exact (Law.pr_le_one _ _).trans
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ crowded)))
  let choices : Finset (Finset (I × Fin k)) := {old | t * #I ≤ 2 * #old}
  have count : (#choices : ℝ) ≤ 2 ^ (#I * k) := mod_cast (card_le_univ choices).trans_eq (by simp)
  have each (old : Finset (I × Fin k)) (many : old ∈ choices) :
      ((unif (Fin n)).iid (I × Fin k)).pr (AreOld V old) ≤ √(B / n) ^ (t * #I) :=
    calc _ ≤ (B / n : ℝ) ^ #old := pr_areOld_le (by simpa [mul_comm] using few) old
      _ = √(B / n) ^ (2 * #old) := by rw [pow_mul, Real.sq_sqrt (by positivity)]
      _ ≤ √(B / n) ^ (t * #I) := pow_le_pow_of_le_one (Real.sqrt_nonneg _) roomy (mem_filter.1 many).2
  calc _ ≤ ((model.tuple n k).iid ι).pr fun A => ∃ old ∈ choices, AreOld V old (entriesIn I A) :=
        Law.pr_mono _ fun A closed =>
          (ClosedOver.exists_old closed).imp fun old h => ⟨mem_filter.2 ⟨mem_univ _, h.1⟩, h.2⟩
    _ ≤ 2 ^ #I * ((unif (Fin n)).iid (I × Fin k)).pr fun a => ∃ old ∈ choices, AreOld V old a :=
        pr_entriesIn_le model large I fun a => ∃ old ∈ choices, AreOld V old a
    _ ≤ 2 ^ #I * (2 ^ (#I * k) * √(B / n) ^ (t * #I)) := by
        refine mul_le_mul_of_nonneg_left ((Law.pr_exists_mem_le_card_mul _ _ each).trans ?_) (pow_nonneg zero_le_two _)
        exact mul_le_mul_of_nonneg_right count (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = closedBound k t n B ^ #I := by
        rw [closedBound]
        generalize √(B / n) = root
        ring

/-- In the range (5.1), the product `m L q` is as small as one likes once the constant `C` is large. -/
theorem eventually_closedBound_le (k t : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ C in atTop, ∀ n m b L, InRange C t n m b L → m * L * closedBound k t n (2 * k * L) ≤ ε := by
  obtain ⟨C₀, enough⟩ := exists_nat_ge (4 ^ (k + 1) * (2 * k) ^ t / ε ^ 2)
  rw [div_le_iff₀ (by positivity)] at enough
  filter_upwards [eventually_ge_atTop C₀] with C large n m b L inRange
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (zero_lt_two.trans_le inRange.two_le)
  have sparse : (C₀ : ℝ) * L ^ (t + 2) * m ^ 2 ≤ n ^ t := mod_cast (inRange.mono large).sparse
  refine le_of_pow_le_pow_left₀ two_ne_zero pos.le ?_
  calc (m * L * closedBound k t n (2 * k * L)) ^ 2 = 4 ^ (k + 1) * (2 * k) ^ t * (L ^ (t + 2) * m ^ 2 / n ^ t) := by
        rw [mul_pow, closedBound_sq]
        push_cast
        ring
    _ ≤ C₀ * ε ^ 2 * (L ^ (t + 2) * m ^ 2 / n ^ t) := mul_le_mul_of_nonneg_right enough (by positivity)
    _ = ε ^ 2 * (C₀ * L ^ (t + 2) * m ^ 2 / n ^ t) := by ring
    _ ≤ ε ^ 2 := mul_le_of_le_one_right (sq_nonneg ε) ((div_le_one (by positivity)).2 sparse)

end SparseSearchToDecision
