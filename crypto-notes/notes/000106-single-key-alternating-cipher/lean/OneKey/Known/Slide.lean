import OneKey.Known.Distinguishers
import OneKey.Statements

/-!
# The slide attack

If the rounds are identical, one more round can be applied before the cipher or after it, with the same result. This gives
the relation `E (P u) = K + P (E (K + u))`, whatever the number of rounds. A set of `O(√N)` blocks contains two pairs
`u, K + u` for every key `K`, so the values of `E ∘ P` and `P ∘ E` on that set test all keys twice.
-/

namespace OneKey
open Equiv Finset

namespace Known

variable {n : ℕ}

theorem onePermutation_repeated (r : ℕ) (K x : Block n) (P : Unit → Perm (Block n)) :
    onePermutation (fun _ : Fin (r + 1) => K) P x = (fun v => K + P () v)^[r] (K + x) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem slide (r : ℕ) (K u : Block n) (P : Unit → Perm (Block n)) :
    onePermutation (fun _ : Fin (r + 1) => K) P (P () u) =
      K + P () (onePermutation (fun _ : Fin (r + 1) => K) P (K + u)) := by
  have cancel : K + (K + u) = u := by rw [← add_assoc, ZModModule.add_self, zero_add]
  rw [onePermutation_repeated, onePermutation_repeated, cancel]
  exact Function.iterate_succ_apply' (fun v => K + P () v) r u

/-- Every block is the sum of its two halves, and also of their complements. -/
theorem exists_cover {h : ℕ} (pos : 0 < n) (half : n ≤ 2 * h) : ∃ S : Finset (Block n), #S ≤ 4 * 2 ^ h ∧
    ∀ K, ∃ u : ZMod 2 → Block n, Function.Injective u ∧ ∀ j, u j ∈ S ∧ K + u j ∈ S := by
  let place (x : Bool × ZMod 2 × Block h) : Block n := fun p => x.2.1 +
    if low : p.val < h then (if x.1 then x.2.2 ⟨p, low⟩ else 0) else (if x.1 then 0 else x.2.2 ⟨p - h, by omega⟩)
  refine ⟨univ.image place, card_image_le.trans_eq ?_, fun K => ?_⟩
  · rw [card_univ, Fintype.card_prod, Fintype.card_prod, card_block, ZMod.card, Fintype.card_bool]
    omega
  let bit (p : ℕ) : ZMod 2 := if inside : p < n then K ⟨p, inside⟩ else 0
  refine ⟨fun j => place (true, j, fun p => bit p), fun j j' eq => add_right_cancel (congrFun eq ⟨0, pos⟩), fun j =>
    ⟨mem_image_of_mem _ (mem_univ _), mem_image.2 ⟨(false, j, fun p => bit (p + h)), mem_univ _, funext fun p => ?_⟩⟩⟩
  by_cases low : p.val < h
  · simpa [place, bit, low] using (by decide : ∀ a b : ZMod 2, b = a + (b + a)) (K p) j
  · simpa [place, bit, low, Nat.sub_add_cancel (not_lt.1 low)] using add_comm j (K p)

/-- The test of the key `K` on the pairs `u j, K + u j`. It insists on four different plaintexts. -/
def Slides (K : Block n) (u : ZMod 2 → Block n) (E P : Perm (Block n)) : Prop :=
  (∀ i j, P (u i) ≠ K + u j) ∧ ∀ j, E (P (u j)) = K + P (E (K + u j))

variable {u : ZMod 2 → Block n}

theorem pr_slides_ideal (wide : 8 ≤ 2 ^ n) (distinct : Function.Injective u) (K : Block n) (P : Perm (Block n)) :
    ((unif (Perm (Block n))).pr fun E => Slides K u E P) ≤ 16 / (2 ^ n) ^ 2 := by
  by_cases apart : ∀ i j, P (u i) ≠ K + u j
  · have four := (P.injective.comp distinct).sumElim ((add_right_injective K).comp distinct) apart
    refine le_trans (Law.pr_mono _ fun E h => ⟨fun j => E (K + u j), ?_⟩)
      ((Law.pr_exists_le_card_mul_const _ fun y : ZMod 2 → Block n => pr_predictions_le_pow univ four
        (Sum.elim (fun j => K + P (y j)) y) Fintype.card_pos (by simpa using wide)).trans_eq ?_)
    · rw [Fintype.card_fun, card_block, card_univ, Fintype.card_sum, ZMod.card]
      push_cast
      field_simp
      norm_num
    · rintro (j | j) -
      exacts [h.2 j, rfl]
  · rw [Law.pr_eq_zero _ fun E (h : Slides K u E P) => apart h.1]
    positivity

theorem pr_slides_real (wide : 8 ≤ 2 ^ n) (r : ℕ) (K : Block n) (u : ZMod 2 → Block n) : 1 - 8 / 2 ^ n ≤
    (unif (Unit → Perm (Block n))).pr fun P => Slides K u (onePermutation (fun _ : Fin (r + 1) => K) P) (P ()) := by
  have clash : ((unif (Perm (Block n))).pr fun P => ∃ i j, P (u i) = K + u j) ≤ 8 / 2 ^ n := by
    refine (Law.pr_exists_le_card_mul_const _ fun i =>
      Law.pr_exists_le_card_mul_const _ (p := 2 / 2 ^ n) fun j => ?_).trans_eq (by rw [ZMod.card]; push_cast; ring)
    simpa using pr_predictions_le_pow {u i} Function.injective_id (fun _ => K + u j) Fintype.card_pos
      (by rw [card_block, card_singleton]; omega)
  refine le_trans ?_ (Law.pr_mono _ (E := fun P : Unit → Perm (Block n) => ¬∃ i j, P () (u i) = K + u j) fun P none =>
    ⟨fun i j eq => none ⟨i, j, eq⟩, fun j => slide r K (u j) P⟩)
  rw [unif_pi, Law.pr_not]
  exact sub_le_sub_left ((Law.pr_pi_apply (fun _ : Unit => unif (Perm (Block n))) () _).trans_le clash) 1

end Known

open Known in
theorem identical_rounds_fall : IdenticalRoundsFall := by
  refine ⟨48, fun n r q large budget => ?_⟩
  have hn : 48 ≤ n := by exact_mod_cast large
  have wide : 48 ≤ 2 ^ n := hn.trans Nat.lt_two_pow_self.le
  obtain ⟨S, size, cover⟩ := exists_cover (n := n) (h := (n + 1) / 2) (by omega) (by omega)
  choose u distinct mem using cover
  have affordable : #S * 2 ≤ q := by
    have square : ((2 : ℝ) ^ ((n + 1) / 2)) ^ 2 ≤ 2 ^ n * 2 := by
      rw [← pow_mul, ← pow_succ]
      exact pow_le_pow_right₀ one_le_two (by omega)
    have root : (2 : ℝ) ^ ((n + 1) / 2) / 2 ≤ √(2 ^ n) :=
      Real.le_sqrt_of_sq_le (by linarith [show (0 : ℝ) ≤ 2 ^ n by positivity])
    have : (#S : ℝ) ≤ 4 * 2 ^ ((n + 1) / 2) := by exact_mod_cast size
    exact_mod_cast (by linarith [Real.sqrt_nonneg (2 ^ n)] : (#S * 2 : ℝ) ≤ q)
  have cheap (x : Block n) : Learnable (ι := Unit) (fun _ => 2) fun E P => ((P () x, E (P () x)), P () (E x)) :=
    (((Learnable.primitive () x).bind fun v => (Learnable.cipher v).map (Prod.mk v)).pair
      ((Learnable.cipher x).bind (Learnable.primitive ()))).mono fun a => by cases a <;> simp
  refine le_trans ?_ (sub_le_Adv S cheap affordable (fun E P => ∃ K, Slides K (u K) E (P ())) ?_
    fun P => Law.pr_exists_le_card_mul_const _ fun K => pr_slides_ideal (by omega) (distinct K) K (P ()))
  · have real : 1 - 8 / 2 ^ n ≤ (unif (Unit → Perm (Block n))).ex fun P =>
        (repeatedKey n r).pr fun k => ∃ K, Slides K (u K) (onePermutation k P) (P ()) :=
      ((unif (Block n)).const_le_ex fun K => (pr_slides_real (by omega) r K (u K)).trans (Law.pr_mono _
        (E' := fun P => ∃ K', Slides K' (u K') (onePermutation (fun _ : Fin (r + 1) => K) P) (P ()))
        fun _ h => ⟨K, h⟩)).trans_eq (Law.ex_comm _ _ _)
    refine le_trans ?_ (sub_le_sub_right real _)
    have : (48 : ℝ) ≤ 2 ^ n := by exact_mod_cast wide
    calc (1 / 2 : ℝ) = 1 - 24 / 48 := by norm_num
      _ ≤ 1 - 24 / 2 ^ n := by gcongr
      _ = _ := by rw [Known.card_block]; push_cast; field_simp; ring
  · rintro E P E' P' same ⟨K, apart, slid⟩
    simp only [Prod.mk.injEq] at same
    refine ⟨K, fun i j => (same _ (mem K i).1).1.1 ▸ apart i j, fun j => ?_⟩
    rw [(same _ (mem K j).1).1.2, (same _ (mem K j).2).2, slid]

end OneKey
