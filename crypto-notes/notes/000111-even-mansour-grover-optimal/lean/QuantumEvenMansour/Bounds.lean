import QuantumEvenMansour.Reductions
import QuantumEvenMansour.Independent
import QuantumEvenMansour.Dependent

/-! # The two bounds on Δ(q)

Each model is reduced to two segments or to a cycle, and these have been shown to be secure. -/

noncomputable section
namespace QuantumEvenMansour
open Finset Function Dependent
open Fintype (card)
variable {n r q w ℓ : ℕ} {Key : Type} [Fintype Key] [Nonempty Key] {model : Model} {k : Key → Fin (r + 1) → Block n}
  {δ δ' : ℝ}

theorem card_block (n : ℕ) : card (Block n) = 2 ^ n := by simp

theorem GapAtMost.weaken (h : GapAtMost model k q δ) (le : δ ≤ δ') : GapAtMost model k q δ' :=
  fun A => (h A).trans (add_le_add le_rfl le)

theorem AdvantageAtMost.weaken (h : AdvantageAtMost model k q δ) (le : δ ≤ δ') : AdvantageAtMost model k q δ' :=
  fun A => (h A).trans le

/-- **Lemma 8.2** for all three models. -/
theorem gapAtMost_of_twoSegments (hδ : 0 ≤ δ) (hℓ : 3 ≤ ℓ) (hr : model.rounds (2 * ℓ - 3) (2 * ℓ - 3) (2 * ℓ - 1) ≤ r)
    (h : ∀ first, first + 2 * ℓ ≤ r + 3 → TwoSegmentsSecure (fun K => segmentKeys (k K) ℓ first) ℓ (3 * q) δ) :
    GapAtMost model k q δ := by
  cases model <;> simp only [Model.rounds] at hr
  · exact (h 0 (by omega)).countedQueries hδ hℓ (by omega) nofun
  · exact (h 0 (by omega)).countedQueries hδ hℓ (by omega) nofun
  · exact (h 1 (by omega)).fullCodebook hδ hℓ (by omega)

/-! ## Independent round keys -/

/-- With independent round keys, two segments of 2s + 1 rounds give Δ(q) ≤ 15 q (12 q / N)^(s/2). -/
theorem gap_of_independent {s : ℕ} (hs : 1 ≤ s) (hr : model.rounds (4 * s - 1) (4 * s - 1) (4 * s + 1) ≤ r)
    (uniform : IsUniform k) : GapAtMost model k q (15 * q * √(12 * q / 2 ^ n) ^ s) := by
  refine gapAtMost_of_twoSegments (ℓ := 2 * s + 1) (by positivity) (by omega)
    (by cases model <;> simp only [Model.rounds] at hr ⊢ <;> omega) fun first fits => ?_
  refine (twoSegmentsSecure_of_independent _ s (3 * q) fun b => ?_).weaken (le_of_eq ?_)
  · have distinct : Injective fun c : Fin (2 * s) => Fin.ofNat (r + 1) (first + (if b then 2 * s + 1 - 1 else 0) + c) := by
      intro c c' same
      have := congrArg Fin.val same
      simp only [Fin.val_ofNat] at this
      rw [Nat.mod_eq_of_lt (by split_ifs <;> omega), Nat.mod_eq_of_lt (by split_ifs <;> omega)] at this
      exact Fin.ext (Nat.add_left_cancel this)
    exact (law_comp (isUniform_iff.1 uniform) _).trans (law_restrict distinct)
  · rw [card_block]
    push_cast
    rw [← mul_assoc 4, ← mul_assoc 5]
    norm_num

/-! ## Dependent round keys -/

/-- The three hypotheses on the key schedule, each with the length `w` of a long chain. -/
inductive Schedule (model : Model) (k : Key → Fin (r + 1) → Block n) : (w : ℕ) → Prop
  | adjacent : (∀ i : Fin r, IsUniform fun K => (k K i.castSucc, k K i.succ)) →
    (model = .Q1 → IsUniform fun K => (k K (Fin.last r), k K 0)) → Schedule model k 3
  | single : 1 ≤ n → (∀ i, Injective (k · i)) → Schedule model k 4
  | singleMoreRounds : (∀ i, Injective (k · i)) → Schedule model k 6

/-- Consecutive round keys, from number `start` on, are suitable for an interval. Only in the Q1 model may they wrap
around. -/
theorem Schedule.suitable (h : Schedule model k w) (start : ℕ) (inside : model ≠ .Q1 → start < r) {key : Key → ℕ → Block n}
    (same : ∀ K i, key K (i + 1) = cyclicKeys (k K) (start + i)) : Suitable w key := by
  have injective (h : ∀ i, Injective (k · i)) : ∀ i, 0 < i → i < w → Injective (key · i)
    | i + 1, _, _ => by simp only [same]; exact h _
  cases h with
  | single _ h => exact .inr ⟨.inl rfl, injective h⟩
  | singleMoreRounds h => exact .inr ⟨.inr rfl, injective h⟩
  | adjacent inner around =>
    have pair {i j : Fin (r + 1)} (hi : start % (r + 1) = i) (hj : (i + 1 : ℕ) % (r + 1) = j) :
        (law fun K => (key K 1, key K 2)) = law fun K => (k K i, k K j) := law_congr fun K =>
      Prod.ext ((same K 0).trans (congrArg (k K) (Fin.ext hi)))
        ((same K 1).trans (congrArg (k K) (Fin.ext (by rw [← hj, ← hi, Nat.mod_add_mod]; rfl))))
    refine .inl ⟨rfl, ?_⟩
    obtain lt | last := Nat.lt_succ_iff_lt_or_eq.1 (Nat.mod_lt start r.succ_pos)
    · exact (pair (i := Fin.castSucc ⟨_, lt⟩) (j := Fin.succ ⟨_, lt⟩) rfl (Nat.mod_eq_of_lt (Nat.succ_lt_succ lt))).trans
        (isUniform_iff.1 (inner _))
    · exact (pair (i := Fin.last r) (j := 0) last (Nat.mod_self _)).trans
        (isUniform_iff.1 (around (by_contra fun h => (inside h).not_ge (last.ge.trans (Nat.mod_le _ _)))))

theorem Schedule.length (h : Schedule model k w) : w = 3 ∨ w = 4 ∨ w = 6 := by cases h <;> simp

/-- The reductions at most triple the number of queries, and a query counts as two compressions. Both cost only a constant
factor. -/
theorem scale_queries {B : ℝ} {q' M : ℕ} (hB : 0 ≤ B) (le : q' ≤ 3 * q) :
    B * q' * √(eta w n M (2 * q')) ≤ 18 * B * (q * √(eta w n M q)) :=
  calc _ ≤ B * (3 * q : ℕ) * ((6 : ℕ) * √(eta w n M q)) :=
        mul_le_mul (by gcongr) (sqrt_eta_le (by omega) (by norm_num)) (by positivity) (by positivity)
    _ = _ := by push_cast; ring

/-- From about √N / 60 queries on, the bound exceeds 1 and there is nothing to prove. -/
theorem Schedule.gap_of_many (schedule : Schedule model k w) (hq : 1 ≤ q) (hr : 0 < r) (many : ¬Few (Block n) (6 * q)) :
    GapAtMost model k q (160 * (q * √(eta w n (card Key) q))) := by
  have many : card (Block n) ≤ (160 * q) ^ 2 :=
    calc _ ≤ 100 * (6 * q + 10) ^ 2 := (not_le.1 many).le
      _ ≤ 100 * (16 * q) ^ 2 := by gcongr; omega
      _ = _ := by ring
  have least := inv_card_le_eta (t := q) (schedule.suitable 0 (fun _ => hr)
    (key := fun K i => cyclicKeys (k K) (0 + (i - 1))) fun _ _ => rfl) (card_block n)
    (by rintro rfl; cases schedule; assumption)
  refine gapAtMost_one.weaken (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_)
  rw [← mul_assoc, mul_pow, Real.sq_sqrt (eta_nonneg _ _ _ _), one_pow]
  exact ((div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos)).1 least).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast many) (eta_nonneg _ _ _ _))

/-- Classical queries close the cipher into a cycle. The constant depends on the number of rounds. -/
theorem Schedule.gap_of_cycle (schedule : Schedule .Q1 k w) (hq : 1 ≤ q) (hr : 2 * w ≤ r + 3) (few : Few (Block n) (6 * q)) :
    GapAtMost .Q1 k q (18 * cycleConstant r * (q * √(eta w n (card Key) q))) := by
  have hw := schedule.length
  have secure := cycleSecure_of_suitable (k := fun K => cyclicKeys (k K)) (q := 2 * q) (by omega) hr (card_block n)
    (by omega) (few.mono (by omega)) fun a => schedule.suitable (a + 1) (fun h => (h rfl).elim) fun K i =>
      congrArg (k K) (Fin.ext (by simp only [Fin.val_ofNat, Nat.mod_mod]; congr 1; omega))
  exact secure.q1.weaken (scale_queries (cycleConstant_nonneg r) (by omega))

/-- With enough rounds, every model reduces to two segments. -/
theorem Schedule.gap_of_segments (schedule : Schedule model k w) (hq : 1 ≤ q)
    (hr : model.rounds (4 * w - 5) (4 * w - 5) (4 * w - 3) ≤ r) (few : Few (Block n) (6 * q)) :
    GapAtMost model k q (18 * segmentsConstant w * (q * √(eta w n (card Key) q))) := by
  have hw := schedule.length
  have nonneg := segmentsConstant_nonneg w
  refine gapAtMost_of_twoSegments (ℓ := 2 * w - 1) (by positivity) (by omega)
    (by cases model <;> simp only [Model.rounds] at hr ⊢ <;> omega) fun first fits => ?_
  refine .weaken ?_ (scale_queries nonneg le_rfl)
  exact twoSegmentsSecure_of_suitable hw (card_block n) (by omega) (few.mono (by omega)) fun b a ha =>
    schedule.suitable (first + (if b then 2 * w - 1 - 1 else 0) + a) (fun _ => by split_ifs <;> omega)
      fun K i => congrArg (cyclicKeys (k K)) (add_assoc _ a i).symm

/-- The constant of Theorem 13.1. The cycle is needed only below 4w − 5 rounds, so one constant serves for all `r`. -/
def gapConstant (w : ℕ) : ℝ := max 160 (18 * max (segmentsConstant w) (∑ r ∈ range (4 * w - 5), cycleConstant r))

theorem gapConstant_nonneg (w : ℕ) : 0 ≤ gapConstant w := le_max_of_le_left (by norm_num)

/-- **Theorem 13.1.** Δ(q) = O(q √η). -/
theorem gap_of_dependent (schedule : Schedule model k w) (hq : 1 ≤ q)
    (hr : model.rounds (2 * w - 3) (4 * w - 5) (4 * w - 3) ≤ r) :
    GapAtMost model k q (gapConstant w * (q * √(eta w n (card Key) q))) := by
  have hw := schedule.length
  have weaken {C : ℝ} (le : C ≤ gapConstant w) (h : GapAtMost model k q (C * (q * √(eta w n (card Key) q)))) :=
    h.weaken (mul_le_mul_of_nonneg_right le (mul_nonneg q.cast_nonneg (Real.sqrt_nonneg _)))
  have enough : 2 * w ≤ r + 3 := by cases model <;> simp only [Model.rounds] at hr <;> omega
  obtain few | many := em (Few (Block n) (6 * q))
  · obtain ⟨rfl, short⟩ | long := em (model = .Q1 ∧ r < 4 * w - 5)
    · exact weaken (le_max_of_le_right (mul_le_mul_of_nonneg_left (le_max_of_le_right
        (single_le_sum (fun r _ => cycleConstant_nonneg r) (mem_range.2 short))) (by norm_num)))
        (schedule.gap_of_cycle hq enough few)
    · exact weaken (le_max_of_le_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
        (schedule.gap_of_segments hq (by cases model <;> simp only [Model.rounds, true_and] at hr long ⊢ <;> omega) few)
  · exact weaken (le_max_left _ _) (schedule.gap_of_many hq (by omega) many)

end QuantumEvenMansour
