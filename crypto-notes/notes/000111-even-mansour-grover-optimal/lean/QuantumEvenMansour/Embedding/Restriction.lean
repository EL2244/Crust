import QuantumEvenMansour.Embedding.Bounded

/-! # Restricting to the permutations that contain given entries

This inequality does the work of the decision trees in Lemma 12.3. In its dual form, it says that a function supported on
the permutations containing `S` has little overlap with the tables that lack entries of `S`: their squared coefficients can
be multiplied by N for each such entry, and Bessel's inequality still holds up to a constant.

The proof adds the entries `a` of `S` one at a time. On permutations that contain `a`, the identities of `Wave` rewrite a
wave that lacks `a` as a small multiple of waves that have it. -/

noncomputable section
namespace QuantumEvenMansour.Waves
open Equiv Finset
open Fintype (card)
variable {X : Type} [Fintype X] [DecidableEq X] {t : ℕ} {S I : Table X} {a e₀ : X × X} {φ : Perm X → ℝ}

/-! ## Changing one entry is at most two-to-one -/

theorem sum_comp_le (e : X × X) {g : Table X → Table X} (near : ∀ I, g I = insert e I ∨ g I = I.erase e) (F : Table X → ℝ)
    (nonneg : ∀ I, 0 ≤ F I) : ∑ I, F (g I) ≤ 2 * ∑ I, F I := by
  let toggle (I : Table X) : Table X := if e ∈ I then I.erase e else insert e I
  have involutive : Function.Involutive toggle := fun I => by by_cases mem : e ∈ I <;> simp [toggle, mem]
  have each (I : Table X) : F (g I) ≤ F I + F (toggle I) := by
    rcases near I with h | h <;> by_cases mem : e ∈ I <;> simp [toggle, h, mem, nonneg]
  refine (sum_le_sum fun I _ => each I).trans_eq ?_
  rw [sum_add_distrib, involutive.bijective.sum_comp F, two_mul]

theorem sum_entry_le (x : Bool × X) (F : X × X → ℝ) (nonneg : ∀ e, 0 ≤ F e) : ∑ y, F (entry x y) ≤ ∑ e, F e :=
  (sum_image fun _ _ _ _ h => entry_injective x h).ge.trans (sum_le_univ_sum_of_nonneg nonneg)

/-! ## The two rewritings -/

/-- The part of `φ` on the permutations that contain `e`. -/
def cut (e : X × X) (φ : Perm X → ℝ) (P : Perm X) : ℝ := if P e.1 = e.2 then φ P else 0

theorem sum_inner_cut (φ : Perm X → ℝ) : ∑ e, ⟪cut e φ, cut e φ⟫ = card X * ⟪φ, φ⟫ := by
  simp only [inner_eq_expect, ← expect_sum_comm, mul_expect]
  exact expect_congr rfl fun P _ => by simp [cut, Fintype.sum_prod_type]

theorem inner_wave_of_unrecorded (small : 2 * #I < card X) (has : ∀ P, φ P ≠ 0 → P a.1 = a.2)
    (fresh : ∀ e ∈ I, e.1 ≠ a.1 ∧ e.2 ≠ a.2) :
    ⟪wave I, φ⟫ = ((card X - 2 * #I) * ⟪wave (insert a I), φ⟫ + ∑ e ∈ I, ⟪wave (insert a I), cut e φ⟫) /
      √((card X : ℝ) - #I) ^ 3 := by
  simp only [inner_eq_expect, ← expect_sum_comm, mul_expect, ← expect_add_distrib, expect_div]
  refine expect_congr rfl fun P _ => ?_
  have count : ∑ e ∈ I, cut e φ P = (#I - missing I P) * φ P := by
    simp only [cut, ← sum_filter, sum_const, nsmul_eq_mul, missing]
    rw [← card_filter_add_card_filter_not (s := I) fun e => P e.1 = e.2, Nat.cast_add, add_sub_cancel_right]
  rw [← mul_sum, count]
  by_cases zero : φ P = 0
  · simp [zero]
  · rw [wave_of_unrecorded small fresh (has P zero)]
    ring

/-- Removes the entry that has its side `b` in common with `e` and its other side with `a`, and puts in `e` and `a`. -/
def repair (b : Bool) (a e : X × X) (I : Table X) : Table X :=
  insert a (insert e (I.erase (if b then (a.1, e.2) else (e.1, a.2))))

theorem inner_wave_of_clash (small : 2 * #I < card X) (has : ∀ P, φ P ≠ 0 → P a.1 = a.2) (matching : IsMatching I)
    (mem : e₀ ∈ I) (ne : e₀ ≠ a) {b : Bool} (clash : side (!b) e₀ = side (!b) a) :
    ⟪wave I, φ⟫ = -(∑ y, ⟪wave (repair b a (entry (b, side b e₀) y) I), cut (entry (b, side b e₀) y) φ⟫) /
      √((card X : ℝ) - #I) ^ 3 := by
  simp only [inner_eq_expect, ← expect_sum_comm, ← expect_neg_distrib, expect_div]
  refine expect_congr rfl fun P _ => ?_
  simp only [cut, has_entry_iff, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  by_cases zero : φ P = 0
  · simp [zero]
  obtain ⟨u, v⟩ := a
  obtain ⟨u₀, v₀⟩ := e₀
  obtain rfl : P u = v := has P zero
  cases b
  · obtain rfl : v₀ = P u := clash
    rw [wave_of_missing small matching mem fun h => ne (by rw [show u₀ = u from P.injective h]), insert_comm]
    simp only [repair, entry, side, Shared.Quantum.bothWays, Bool.false_eq_true, ite_false, Equiv.symm_apply_apply]
    ring
  · obtain rfl : u₀ = u := clash
    rw [wave_of_missing small matching mem fun h => ne (Prod.ext rfl h.symm)]
    simp only [repair, entry, side, Shared.Quantum.bothWays, ite_true]
    ring

/-! ## The induction -/

theorem mul_sq_div_le {N s : ℕ} (small : 2 * s < N) (z : ℝ) : N * (z / √((N : ℝ) - s) ^ 3) ^ 2 ≤ 8 / N ^ 2 * z ^ 2 := by
  have small : 2 * (s : ℝ) < N := by exact_mod_cast small
  have pos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) small
  rw [div_pow, pow_right_comm, Real.sq_sqrt (by linarith)]
  calc N * (z ^ 2 / ((N : ℝ) - s) ^ 3) ≤ N * (z ^ 2 / (N / 2) ^ 3) := by gcongr; linarith
    _ = _ := by field_simp; ring

/-- The squared coefficient of `I`, times N for each entry of `S` that it lacks. -/
def load (S : Table X) (t : ℕ) (φ : Perm X → ℝ) (I : Table X) : ℝ :=
  if #I ≤ t then (card X : ℝ) ^ #(S \ I) * ⟪wave I, φ⟫ ^ 2 else 0

theorem load_nonneg (I : Table X) : 0 ≤ load S t φ I := ite_nonneg (by positivity) le_rfl

theorem load_of_unrecorded (small : 2 * t < card X) (new : a ∉ S) (has : ∀ P, φ P ≠ 0 → P a.1 = a.2) (le : #I ≤ t)
    (fresh : ∀ e ∈ I, e.1 ≠ a.1 ∧ e.2 ≠ a.2) :
    card X * load S t φ I ≤
      16 * load S (t + 1) φ (insert a I) + 8 / card X * ∑ e, load S (t + 1) (cut e φ) (insert a I) := by
  have half : 2 * #I < card X := by omega
  have half' : 2 * (#I : ℝ) < card X := by exact_mod_cast half
  have size : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
  have pos : (0 : ℝ) < card X := by linarith
  have key (c : ℝ) (d : X × X → ℝ) :
      ((card X - 2 * #I) * c + ∑ e ∈ I, d e) ^ 2 ≤ 2 * card X ^ 2 * c ^ 2 + card X * ∑ e, d e ^ 2 := by
    have first : ((card X : ℝ) - 2 * #I) ^ 2 * c ^ 2 ≤ card X ^ 2 * c ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg c)
    have second : (∑ e ∈ I, d e) ^ 2 ≤ card X / 2 * ∑ e, d e ^ 2 := sq_sum_le_card_mul_sum_sq.trans
      (mul_le_mul (by linarith) (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    linarith [sq_nonneg ((card X - 2 * #I) * c - ∑ e ∈ I, d e)]
  simp only [load, ite_eq_left le, ite_eq_left ((card_insert_le a I).trans (Nat.succ_le_succ le)),
    sdiff_insert_of_notMem new, ← mul_sum]
  rw [mul_left_comm, inner_wave_of_unrecorded half has fresh]
  refine (mul_le_mul_of_nonneg_left ((mul_sq_div_le half _).trans (mul_le_mul_of_nonneg_left (key _ _) (by positivity)))
    (by positivity)).trans_eq ?_
  field_simp
  ring

theorem load_of_clash (small : 2 * t < card X) (new : a ∉ S) (few : #S ≤ 3) (has : ∀ P, φ P ≠ 0 → P a.1 = a.2) (le : #I ≤ t)
    (matching : IsMatching I) (mem : e₀ ∈ I) (ne : e₀ ≠ a) {b : Bool} (clash : side (!b) e₀ = side (!b) a) :
    card X * load S t φ I ≤ 32 / card X * ∑ e, load S (t + 1) (cut e φ) (repair b a e I) := by
  have half : 2 * #I < card X := by omega
  have one : (1 : ℝ) ≤ card X := Nat.one_le_cast.2 (by omega)
  have pos : (0 : ℝ) < card X := by linarith
  -- An entry of `S` that the repair brings in lowers the weight by a factor N, but there are few of these.
  let loss (e : X × X) : ℝ := if e ∈ S then card X else 0
  have loss_nonneg (e) : 0 ≤ loss e := ite_nonneg pos.le le_rfl
  have losses : ∑ y, (1 + loss (entry (b, side b e₀) y)) ≤ 4 * card X := by
    have total := sum_entry_le (b, side b e₀) loss loss_nonneg
    rw [show ∑ e, loss e = #S * card X by simp [loss]] at total
    rw [sum_add_distrib, sum_const, card_univ, nsmul_one]
    nlinarith [show (#S : ℝ) ≤ 3 by exact_mod_cast few]
  have weight (e) : (card X : ℝ) ^ #(S \ I) ≤ (1 + loss e) * card X ^ #(S \ repair b a e I) := by
    have sub (e') (he' : e' ∈ S \ I) (ne : e' ≠ e) : e' ∈ S \ repair b a e I := by
      obtain ⟨inS, out⟩ := mem_sdiff.1 he'
      simp [repair, inS, out, ne, ne_of_mem_of_not_mem inS new]
    by_cases inS : e ∈ S
    · have : #(S \ I) ≤ #(S \ repair b a e I) + 1 :=
        (card_le_card fun e' he' => mem_insert.2 (or_iff_not_imp_left.2 (sub e' he'))).trans (card_insert_le e _)
      refine (pow_le_pow_right₀ one this).trans ?_
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by simp [loss, inS]) (by positivity)
    · simpa [loss, inS] using
        pow_le_pow_right₀ one (card_le_card fun e' he' => sub e' he' (ne_of_mem_of_not_mem (mem_sdiff.1 he').1 inS))
  have size (y) : #(repair b a (entry (b, side b e₀) y) I) ≤ t + 1 := by
    have removed : (if b then (a.1, (entry (b, side b e₀) y).2) else ((entry (b, side b e₀) y).1, a.2)) = e₀ := by
      cases b
      · exact Prod.ext rfl clash.symm
      · exact Prod.ext clash.symm rfl
    rw [repair, removed]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans ((card_erase_add_one mem).trans_le le)))
  have cauchy := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun y => ⟪wave (repair b a (entry (b, side b e₀) y) I), cut (entry (b, side b e₀) y) φ⟫)
    (f := fun y => (1 + loss (entry (b, side b e₀) y)) / card X ^ #(S \ I))
    (g := fun y => load S (t + 1) (cut (entry (b, side b e₀) y) φ) (repair b a (entry (b, side b e₀) y) I))
    (fun y _ => div_nonneg (add_nonneg zero_le_one (loss_nonneg _)) (by positivity)) (fun y _ => load_nonneg _) fun y _ => by
      rw [load, ite_eq_left (size y), ← mul_assoc, div_mul_eq_mul_div]
      exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_div (by positivity)).2 (weight _))
  rw [← sum_div] at cauchy
  have bound := cauchy.trans (mul_le_mul (div_le_div_of_nonneg_right losses (by positivity))
    (sum_entry_le _ (fun e => load S (t + 1) (cut e φ) (repair b a e I)) fun _ => load_nonneg _)
    (sum_nonneg fun _ _ => load_nonneg _) (by positivity))
  rw [load, ite_eq_left le, mul_left_comm, inner_wave_of_clash half has matching mem ne clash, neg_div, neg_sq]
  refine (mul_le_mul_of_nonneg_left ((mul_sq_div_le half _).trans (mul_le_mul_of_nonneg_left bound (by positivity)))
    (by positivity)).trans_eq ?_
  field_simp
  ring

theorem load_insert_le (small : 2 * t < card X) (new : a ∉ S) (few : #S ≤ 3) (has : ∀ P, φ P ≠ 0 → P a.1 = a.2)
    (I : Table X) :
    load (insert a S) t φ I ≤ load S (t + 1) φ I +
      (16 * load S (t + 1) φ (insert a I) + 8 / card X * ∑ e, load S (t + 1) (cut e φ) (insert a I)) +
      ∑ b, 32 / card X * ∑ e, load S (t + 1) (cut e φ) (repair b a e I) := by
  have first : 0 ≤ load S (t + 1) φ I := load_nonneg I
  have second : 0 ≤ 16 * load S (t + 1) φ (insert a I) + 8 / card X * ∑ e, load S (t + 1) (cut e φ) (insert a I) :=
    add_nonneg (mul_nonneg (by norm_num) (load_nonneg _)) (mul_nonneg (by positivity) (sum_nonneg fun _ _ => load_nonneg _))
  have third (b) : 0 ≤ 32 / card X * ∑ e, load S (t + 1) (cut e φ) (repair b a e I) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => load_nonneg _)
  have left := third false
  have right := third true
  rw [Fintype.sum_bool]
  by_cases le : #I ≤ t
  swap
  · linarith [show load (insert a S) t φ I = 0 from ite_eq_right le]
  by_cases matching : IsMatching I
  swap
  · linarith [show load (insert a S) t φ I = 0 by simp [load, wave_eq_zero matching]]
  by_cases mem : a ∈ I
  · linarith [show load (insert a S) t φ I = load S (t + 1) φ I by
      rw [load, load, ite_eq_left le, ite_eq_left (by omega), insert_sdiff_of_mem _ mem]]
  rw [show load (insert a S) t φ I = card X * load S t φ I by
    rw [load, load, ite_eq_left le, ite_eq_left le, insert_sdiff_of_notMem _ mem, card_insert_of_notMem (by simp [new]),
      pow_succ', mul_assoc]]
  by_cases clash : ∃ e ∈ I, ∃ b, side (!b) e = side (!b) a
  · obtain ⟨e, he, b, clash⟩ := clash
    have := load_of_clash small new few has le matching he (ne_of_mem_of_not_mem he mem) clash
    cases b <;> linarith
  · linarith [load_of_unrecorded small new has le fun e he =>
      ⟨fun h => clash ⟨e, he, true, h⟩, fun h => clash ⟨e, he, false, h⟩⟩]

theorem sum_load_le (few : #S ≤ 4) (small : Small X (t + #S)) (has : ∀ P, φ P ≠ 0 → Extends P S) :
    ∑ I, load S t φ I ≤ 8 * 561 ^ #S * ⟪φ, φ⟫ := by
  induction S using Finset.induction_on generalizing t φ with
  | empty => simpa [load, sum_filter] using wave_bessel small φ
  | insert a S new ih =>
    rw [card_insert_of_notMem new] at few small ⊢
    have := small.linear
    have pos := small.card_pos
    have hasS (P) (ne : φ P ≠ 0) : Extends P S := fun e he => has P ne e (mem_insert_of_mem he)
    have whole := ih (t := t + 1) (by omega) (small.mono (by omega)) hasS
    have cuts : (∑ e, ∑ I, load S (t + 1) (cut e φ) I) / card X ≤ 8 * 561 ^ #S * ⟪φ, φ⟫ := by
      rw [div_le_iff₀' pos, mul_left_comm, ← sum_inner_cut, mul_sum]
      exact sum_le_sum fun e _ => ih (by omega) (small.mono (by omega)) fun P ne => hasS P (ite_ne_right_iff.1 ne).2
    have inserted (e : X × X) := sum_comp_le e (g := insert e) fun _ => .inl rfl
    have moved {c d : ℝ} {g : X × X → Table X → Table X} (hc : 0 ≤ c)
        (h : ∀ e, ∑ I, load S (t + 1) (cut e φ) (g e I) ≤ d * ∑ I, load S (t + 1) (cut e φ) I) :
        ∑ I, c / card X * ∑ e, load S (t + 1) (cut e φ) (g e I) ≤
          c * d * ((∑ e, ∑ I, load S (t + 1) (cut e φ) I) / card X) := by
      rw [← mul_sum, sum_comm]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => h e) (by positivity)).trans_eq ?_
      rw [← mul_sum]
      ring
    have added := moved (c := 8) (g := fun _ => insert a) (by norm_num) fun e => inserted a _ load_nonneg
    have repaired (b) := moved (c := 32) (d := 8) (g := repair b a) (by norm_num) fun e => by
      have first := inserted a (load S (t + 1) (cut e φ)) load_nonneg
      have second := inserted e (fun I => load S (t + 1) (cut e φ) (insert a I)) fun _ => load_nonneg _
      refine (sum_comp_le _ (fun _ => .inr rfl) (fun I => load S (t + 1) (cut e φ) (insert a (insert e I)))
        fun _ => load_nonneg _).trans ?_
      linarith
    refine (sum_le_sum fun I _ =>
      load_insert_le (by omega) new (by omega) (fun P ne => has P ne a (mem_insert_self a S)) I).trans ?_
    simp only [Fintype.sum_bool, sum_add_distrib]
    rw [← mul_sum, pow_succ]
    linarith [inserted a (load S (t + 1) φ) load_nonneg, repaired true, repaired false]

/-- **Each entry of `S` that a table lacks costs a factor O(1 / N).** -/
theorem dominated_restrict (few : #S ≤ 4) (small : Small X (t + 4)) :
    Dominated (fun I : Table X => #I ≤ t) (fun I P => if Extends P S then wave I P else 0)
      fun I => 8 * 561 ^ 4 * ∏ e ∈ S, if e ∈ I then 1 else 1 / (card X : ℝ) := by
  have pos := small.card_pos
  have product (I : Table X) : (∏ e ∈ S, if e ∈ I then 1 else 1 / (card X : ℝ)) = 1 / card X ^ #(S \ I) := by
    rw [prod_ite, prod_const_one, one_mul, prod_const, ← sdiff_eq_filter, one_div_pow]
  simp only [product]
  refine dominated_of_bessel (fun I => by positivity) fun f => ?_
  let φ (P : Perm X) : ℝ := if Extends P S then f P else 0
  have shorter : ⟪φ, φ⟫ ≤ ⟪f, f⟫ := by
    rw [inner_self, inner_self]
    exact expect_le_expect fun P _ => by simp only [φ]; split_ifs <;> simp [sq_nonneg]
  have move (I : Table X) : ⟪fun P => if Extends P S then wave I P else 0, f⟫ = ⟪wave I, φ⟫ := by
    simp only [inner_eq_expect, φ, ite_mul, mul_ite, zero_mul, mul_zero]
  calc _ = (∑ I, load S t φ I) / (8 * 561 ^ 4) := by
        simp only [load, ← sum_filter, sum_div, move]
        exact sum_congr rfl fun I _ => by field_simp
    _ ≤ ⟪f, f⟫ := by
        rw [div_le_iff₀' (by positivity)]
        refine (sum_load_le few (small.mono (by omega)) fun P ne => (ite_ne_right_iff.1 ne).1).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) few) (by norm_num)) shorter
          (self_inner_nonneg φ) (by positivity)

end QuantumEvenMansour.Waves
