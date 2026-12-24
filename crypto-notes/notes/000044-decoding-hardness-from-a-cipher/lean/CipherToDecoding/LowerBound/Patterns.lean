import CipherToDecoding.LowerBound.Steps
import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.Estimates

/-!
# Isolating one text by its patterns

Steps 1 and 3 of Lemma 17.5. Each text shows a pattern of `m` bits at each of `2 H` places. For most lists of texts,
every small set of them shows many different patterns at most places. At such a place, the texts whose pattern begins
like the key's are, with constant probability, a non-empty and much smaller subset. A few such steps leave a single
text.
-/

namespace CipherToDecoding.LowerBound
open Complexity Finset Function

variable {I : Type} {m l H : ℕ}

/-- The first `l` bits of a pattern, followed by zeros. -/
def start (l : ℕ) (v : Fin m → F2) : Fin m → F2 := fun j => if j.val < l then v j else 0

theorem start_eq_iff {v v' : Fin m → F2} : start l v = start l v' ↔ ∀ j : Fin m, j.val < l → v j = v' j :=
  funext_iff.trans (forall_congr' fun j => by by_cases h : j.val < l <;> simp [start, h])

/-- The different starts of the patterns of the texts `T`. -/
def starts (l : ℕ) (Y : I → Fin m → F2) (T : Finset I) : Finset (Fin m → F2) := T.image fun s => start l (Y s)

/-- Each start has the probability `2 ^ (-l)`. -/
theorem pr_start_mem (short : l ≤ m) {Y : I → Fin m → F2} {T : Finset I} {V : Finset (Fin m → F2)}
    (sub : V ⊆ starts l Y T) : ((unif (Fin m → F2)).pr fun v => start l v ∈ V) = #V / 2 ^ l := by
  rw [← pr_law (start l) (· ∈ V), Law.pr_mem, sum_congr rfl (g := fun _ => (1 / 2 ^ l : ℝ)), sum_const, nsmul_eq_mul,
    mul_one_div]
  intro π hπ
  obtain ⟨s, -, rfl⟩ := mem_image.1 (sub hπ)
  rw [Law.mass_def, pr_law]
  refine (Law.pr_congr _ fun v => ?_).trans <| (pr_eq_of_unif (law_restrict (Ω := F2) (Fin.castLE_injective short))
    fun j => Y s (Fin.castLE short j)).trans (by simp)
  rw [start_eq_iff, funext_iff]
  exact ⟨fun h j => h _ j.2, fun h j lt => h ⟨j, lt⟩⟩

/-! ## Most lists are varied -/

/-- An exponential moment: if there are many more starts than texts, then few texts repeat a start. -/
theorem ex_inv_pow_starts_le [Fintype I] (short : l ≤ m) (T : Finset I) (few : 2 ^ 16 * #T ≤ 2 ^ l) :
    ((unif (I → Fin m → F2)).ex fun Y => (1 / 2 ^ 16) ^ #(starts l Y T)) ≤ (1 / 2 ^ 15) ^ #T := by
  classical
  have nonneg (k : ℕ) : (0 : ℝ) ≤ (1 / 2 ^ 16) ^ k := by positivity
  induction T using Finset.induction_on with
  | empty => simp [starts]
  | insert a T new ih =>
    rw [card_insert_of_notMem new] at few ⊢
    rw [pow_succ _ #T]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num))
    rw [← Law.ex_mul_const, unif_fun, Law.ex_pi_update _ a]
    refine Law.ex_mono _ fun Y => ?_
    have one_more (v) : starts l (update Y a v) (insert a T) = insert (start l v) (starts l Y T) := by
      rw [starts, image_insert, update_self]
      exact congrArg _ (image_congr fun s hs => by simp only [update_of_ne (ne_of_mem_of_not_mem (mem_coe.1 hs) new)])
    have rare : (#(starts l Y T) / 2 ^ l : ℝ) ≤ 1 / 2 ^ 16 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : #(starts l Y T) ≤ #T := card_image_le
      exact_mod_cast (by omega : #(starts l Y T) * 2 ^ 16 ≤ 1 * 2 ^ l)
    rw [← pr_start_mem short subset_rfl] at rare
    simp only [one_more, card_insert_eq_ite, pow_ite]
    rw [Law.ex_ite, pow_succ _ #(starts l Y T)]
    linarith [mul_le_mul_of_nonneg_right rare (nonneg #(starts l Y T)),
      mul_nonneg ((unif _).pr_nonneg fun v => start l v ∈ starts l Y T) (nonneg #(starts l Y T))]

/-- The length of start that is used for a set of texts. -/
def level (T : Finset I) : ℕ := Nat.log 2 #T + 17

/-- On average over the places, every small set of texts shows more than `7 / 8` as many starts as it has members. -/
def Varied (Y : Fin (2 * H) → I → Fin m → F2) : Prop :=
  ∀ T : Finset I, T.Nonempty → level T ≤ m → 7 * (H * #T) < 4 * ∑ a, #(starts (level T) (Y a) T)

/-- One small set of texts rarely shows few starts. -/
theorem pr_few_starts_le [Fintype I] (T : Finset I) (short : level T ≤ m) :
    ((unif (Fin (2 * H) → I → Fin m → F2)).pr fun Y => 4 * ∑ a, #(starts (level T) (Y a) T) ≤ 7 * (H * #T)) ≤
      (1 / 2) ^ (2 * (H * #T)) := by
  have next := Nat.lt_pow_succ_log_self one_lt_two #T
  have moment := ex_inv_pow_starts_le short T (by rw [level, pow_add]; rw [Nat.pow_succ] at next; omega)
  simp only [← one_div_pow, ← pow_mul] at moment
  have nonneg (k : ℕ) : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have pos : (0 : ℝ) < (1 / 2) ^ (28 * (H * #T)) := pow_pos (by norm_num) _
  refine le_trans (Law.pr_mono _ fun Y low => ?_) ((Law.pr_ge_le _
    (φ := fun Y : Fin (2 * H) → I → Fin m → F2 => ∏ a, (1 / 2) ^ (16 * #(starts (level T) (Y a) T)))
    (fun _ => prod_nonneg fun _ _ => nonneg _) pos).trans ((div_le_iff₀ pos).2 ?_))
  · rw [prod_pow_eq_pow_sum, ← mul_sum]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · rw [ex_unif_prod fun _ (Y : I → Fin m → F2) => (1 / 2 : ℝ) ^ (16 * #(starts (level T) Y T)), prod_const,
      card_univ, Fintype.card_fin]
    refine (pow_le_pow_left₀ (Law.ex_nonneg _ _ fun _ => nonneg _) moment _).trans_eq ?_
    rw [← pow_mul, ← pow_add]
    exact congrArg _ (by ring)

/-- **Step 1 of Lemma 17.5,** by a union bound over the sets of texts. -/
theorem pr_not_varied [Fintype I] (few : Fintype.card I ≤ 2 ^ H) :
    ((unif (Fin (2 * H) → I → Fin m → F2)).pr fun Y => ¬Varied Y) ≤ Real.exp 1 / 2 ^ H := by
  have nonneg (k : ℕ) : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  simp only [Varied, not_forall, not_lt]
  calc _ ≤ ∑ T : Finset I, (1 / 2 : ℝ) ^ (H * #T + H) := by
        refine (Law.pr_exists_le _ _).trans (sum_le_sum fun T _ => ?_)
        by_cases small : T.Nonempty ∧ level T ≤ m
        · have := Nat.le_mul_of_pos_right H (card_pos.2 small.1)
          exact ((Law.pr_mono _ fun _ h => h.2.2).trans (pr_few_starts_le T small.2)).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        · exact (Law.pr_eq_zero _ fun _ h => small ⟨h.1, h.2.1⟩).trans_le (nonneg _)
    _ = (1 + (1 / 2) ^ H) ^ Fintype.card I / 2 ^ H := by
      rw [← card_univ, ← prod_const (1 + _), prod_one_add, powerset_univ, sum_div]
      exact sum_congr rfl fun T _ => by rw [prod_const, pow_add, pow_mul, one_div_pow 2 H, mul_one_div]
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
        ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans ?_) (by positivity)
      rw [← Real.exp_nat_mul, Real.exp_le_exp, one_div_pow, mul_one_div, div_le_one (by positivity)]
      exact_mod_cast few

/-! ## A varied list lets the key isolate a text -/

variable {Y : Fin (2 * H) → I → Fin m → F2} {r : ℕ}

/-- Among any `H + 1` places there is one at which a small set `T` of texts shows more than `3 |T| / 4` starts. -/
theorem Varied.exists_many_starts (varied : Varied Y) {T : Finset I} (nonempty : T.Nonempty) (short : level T ≤ m)
    {U : Finset (Fin (2 * H))} (many : H < #U) : ∃ a ∈ U, 3 * #T < 4 * #(starts (level T) (Y a) T) := by
  by_contra! poor
  have total := sum_le_sum (s := univ) (g := fun _ => 4 * #T)
    (f := fun a => 4 * #(starts (level T) (Y a) T) + if a ∈ U then #T else 0) fun a _ => by
      have : #(starts (level T) (Y a) T) ≤ #T := card_image_le
      split_ifs with ha
      · have := poor a ha; omega
      · omega
  rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul] at total
  linarith [varied T nonempty short, Nat.mul_le_mul_right #T many.le]

/-- Call a value of `f` *light* if at most `size` members of `T` have it. If `f` has many values, and `T` has room for
only `k` heavy ones, then many values are light. -/
theorem many_light_values {V : Type} [DecidableEq V] {f : I → V} {T : Finset I} {size k : ℕ} (bound : #T ≤ size * k)
    (many : 3 * min #T (k * 2) < 4 * #(T.image f)) :
    min #T (k * 2) ≤ 4 * #{π ∈ T.image f | #{s ∈ T | f s = π} ≤ size} := by
  let count (π) := #{s ∈ T | f s = π}
  let light := {π ∈ T.image f | count π ≤ size}
  let heavy := {π ∈ T.image f | ¬count π ≤ size}
  have texts : #light * 1 + #heavy * (size + 1) ≤ #T := by
    rw [card_eq_sum_card_image f T, ← sum_filter_add_sum_filter_not _ (count · ≤ size)]
    have one := card_nsmul_le_sum light count 1 fun _ h =>
      let ⟨s, hs⟩ := mem_image.1 (mem_filter.1 h).1
      card_pos.2 ⟨s, mem_filter.2 hs⟩
    have more := card_nsmul_le_sum heavy count (size + 1) fun _ h => Nat.lt_of_not_le (mem_filter.1 h).2
    exact add_le_add one more
  have all : #light + #heavy = #(T.image f) := card_filter_add_card_filter_not _
  rw [mul_add_one] at texts
  have size_pos : 0 < size := Nat.pos_of_mul_pos_right (b := k) (by omega)
  have few_heavy : #heavy ≤ k := Nat.le_of_mul_le_mul_left (by rw [mul_comm]; omega) size_pos
  have := Nat.le_mul_of_pos_right #heavy size_pos
  change _ ≤ 4 * #light
  omega

/-- Among any `H + 1` places there is one at which a random pattern may well shrink `T` by the factor `2 ^ r`. -/
theorem Varied.exists_place (varied : Varied Y) (long : r + 18 ≤ m) {T : Finset I} {size : ℕ} (nonempty : T.Nonempty)
    (bound : #T ≤ size * 2 ^ r) {U : Finset (Fin (2 * H))} (many : H < #U) :
    ∃ a ∈ U, ∃ l ≤ m, 1 / 2 ^ 19 ≤ (unif (Fin m → F2)).pr fun v =>
      {s ∈ T | start l (Y a s) = start l v}.Nonempty ∧ #{s ∈ T | start l (Y a s) = start l v} ≤ size := by
  obtain ⟨T', sub, card⟩ := exists_subset_card_eq (min_le_left #T (2 ^ (r + 1)))
  have pos : 0 < #T' := card ▸ lt_min (card_pos.2 nonempty) (Nat.two_pow_pos _)
  have short : level T' ≤ m := by
    have := (Nat.log_mono_right (b := 2) (card.trans_le (min_le_right _ _))).trans_eq (Nat.log_pow one_lt_two _)
    rw [level]
    omega
  obtain ⟨a, ha, rich⟩ := varied.exists_many_starts (card_pos.1 pos) short many
  let light := {π ∈ starts (level T') (Y a) T | #{s ∈ T | start (level T') (Y a s) = π} ≤ size}
  have quarter : #T' ≤ 4 * #light := card.trans_le <| many_light_values bound <|
    ((congrArg (3 * ·) card).ge.trans_lt rich).trans_le (Nat.mul_le_mul_left 4 (card_le_card (image_subset_image sub)))
  refine ⟨a, ha, level T', short, le_trans ?_ ((pr_start_mem short (filter_subset _ _ : light ⊆ _)).ge.trans
    (Law.pr_mono _ fun v h => ⟨(mem_image.1 (mem_filter.1 h).1).imp fun _ => mem_filter.2, (mem_filter.1 h).2⟩))⟩
  rw [div_le_div_iff₀ (by positivity) (pow_pos two_pos _)]
  have := Nat.pow_log_le_self 2 pos.ne'
  exact_mod_cast (by rw [level, pow_add]; omega : 1 * 2 ^ level T' ≤ #light * 2 ^ 19)

/-- **Step 3 of Lemma 17.5.** Let the key show a random bit and a random pattern at each place. Very probably there are
at most `d` places, all with the bit 1, at which an odd number of the texts `T`, in fact one, begin like the key. -/
theorem Varied.pr_not_isolated (varied : Varied Y) (long : r + 18 ≤ m) {T : Finset I} {d : ℕ} (nonempty : T.Nonempty)
    (bound : #T ≤ (2 ^ r) ^ d) :
    ((unif (Fin (2 * H) → F2 × (Fin m → F2))).pr fun key =>
      ¬∃ (A : Finset (Fin (2 * H))) (l : Fin (2 * H) → Fin (m + 1)), #A ≤ d ∧
        ∑ s ∈ T, ∏ a ∈ A, (key a).1 * (if start (l a) (Y a s) = start (l a) (key a).2 then 1 else 0) = 1) ≤
      2 ^ d * (1 - 1 / 2 ^ 20 / 2) ^ H := by
  let step (a : Fin (2 * H)) (v : F2 × (Fin m → F2)) (T T' : Finset I) :=
    v.1 = 1 ∧ ∃ l : Fin (m + 1), T' = {s ∈ T | start l (Y a s) = start l v.2}
  let Within (j : ℕ) (T : Finset I) := T.Nonempty ∧ #T ≤ (2 ^ r) ^ j
  have isolates (key j U T) (wins : Wins step (Within 0) key j U T) : ∃ A ⊆ U, ∃ l : Fin (2 * H) → Fin (m + 1),
      #A ≤ j ∧ ∑ s ∈ T, ∏ a ∈ A, (key a).1 * (if start (l a) (Y a s) = start (l a) (key a).2 then 1 else 0) = 1 := by
    induction j generalizing U T with
    | zero => exact ⟨∅, empty_subset _, 0, le_rfl, by simp [le_antisymm wins.2 (card_pos.2 wins.1)]⟩
    | succ j ih =>
      obtain ⟨a, ha, _, ⟨one, l₀, rfl⟩, rest⟩ := wins
      obtain ⟨A, sub, l, small, odd⟩ := ih _ _ rest
      have new : a ∉ A := fun h => notMem_erase a U (sub h)
      refine ⟨insert a A, insert_subset ha (sub.trans (erase_subset _ _)), update l a l₀,
        (card_insert_le _ _).trans (by omega), Eq.trans ?_ odd⟩
      rw [sum_filter]
      refine sum_congr rfl fun s _ => ?_
      rw [prod_insert new, update_self, one, one_mul, ite_mul, one_mul, zero_mul]
      exact if_congr .rfl (prod_congr rfl fun b hb => by rw [update_of_ne (ne_of_mem_of_not_mem hb new)]) rfl
  rw [unif_fun]
  refine le_trans ?_ (pr_not_wins_le (step := step) (unif _) Within (p := 1 / 2 ^ 20) (by norm_num) (reserve := H)
    (fun j T U within many => ?_) (m := H) (j := d) (U := univ) ⟨nonempty, bound⟩
    (by rw [card_univ, Fintype.card_fin]; omega))
  · exact Law.pr_mono _ fun key lost wins => lost ((isolates _ _ _ _ wins).imp fun _ h => h.2)
  · obtain ⟨a, ha, l, short, likely⟩ := varied.exists_place long within.1 within.2 many
    have both := Law.pr_prod_and (unif F2) (unif _) (· = 1) fun v => Within j {s ∈ T | start l (Y a s) = start l v}
    rw [unif_prod_unif, pr_unif_eq, ZMod.card, Nat.cast_ofNat] at both
    refine ⟨a, ha, le_trans ?_ (both.ge.trans (Law.pr_mono _ fun v h => ?_))⟩
    · exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left likely (by norm_num))
    · exact ⟨_, ⟨h.1, ⟨l, by omega⟩, rfl⟩, h.2⟩

end CipherToDecoding.LowerBound
