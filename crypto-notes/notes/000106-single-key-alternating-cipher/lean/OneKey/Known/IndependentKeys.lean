import OneKey.Statements
import OneKey.Ratio.RatioLemma
import OneKey.Advantage.Codebook

/-!
# Independent round keys

The bound of Hoang and Tessaro follows from the ratio lemma. With independent keys each link is shifted by a fresh key, so it
holds with probability at most `q / N` whatever the tables contain. This is the step that fails with one key.

If there are too many queries to the cipher for the ratio lemma, we give away the codebook, as in the proof of Theorem 1.1.
-/

noncomputable section
namespace OneKey
open Equiv Finset

namespace Independent

variable {X : Type} [AddCommGroup X] {r qe qp : ℕ} (g : Fin (r + 1) → Perm X)

/-- Link `i` applies a fixed permutation `g i`, which leaves room for the codebook, and then adds its own round key. -/
def links (k : Fin (r + 1) → X) (i : Fin (r + 1)) : Perm X := Equiv.addLeft (k i) * g i

/-- The cycle of the cipher whose key is the tuple of its round keys. -/
abbrev word : Word (Option (Fin r)) (Fin (r + 1) → X) X := cycle (links g)

/-- Add `c` to the round key that follows position `t`. -/
def shift (t : ℕ) (c : X) (k : Fin (r + 1) → X) : Fin (r + 1) → X :=
  k + fun i => if i.val = (t + 1) % (r + 1) then c else 0

theorem link_shift_self (t : ℕ) (c : X) (k : Fin (r + 1) → X) (u : X) :
    ((word g).link t (shift t c k)).symm u = ((word g).link t k).symm (u - c) := by
  show (g _).symm (-(k _ + if (t + 1) % (r + 1) = (t + 1) % (r + 1) then c else 0) + u) = (g _).symm (-k _ + (u - c))
  rw [ite_eq_left rfl]
  exact congrArg _ (by abel)

theorem link_shift {s t : ℕ} (lt : s < t) (near : t ≤ s + r) (c : X) (k : Fin (r + 1) → X) :
    (word g).link s (shift t c k) = (word g).link s k := by
  have : (s + 1) % (r + 1) ≠ (t + 1) % (r + 1) := fun eq => by
    have := Nat.ModEq.add_le_of_lt eq (by omega)
    omega
  simp [cycle, links, shift, this]

variable [Fintype X] [DecidableEq X] {h : History (Option (Fin r)) X} {ω : World (Option (Fin r)) X}

theorem chains_shift {i j t : ℕ} (le : j ≤ t) (near : t ≤ i + r) (c : X) (k : Fin (r + 1) → X) :
    (word g).chains h (shift t c k) i j = (word g).chains h k i j := by
  refine congrArg card (Finset.ext fun x => ?_)
  simp only [mem_starts]
  refine exists_congr fun p => and_congr_left' (forall₃_congr fun s _ _ => ?_)
  rw [Word.edges, link_shift g (by omega) (by omega), Word.edges]

/-- The bias between two layers, as a function of the round keys. -/
def biasOf (h : History (Option (Fin r)) X) (a b : ℕ) (k : Fin (r + 1) → X) : ℝ :=
  bias (fun i j => 2 * (word g).chains h k i j / Fintype.card X) a b

theorem biasOf_of_lt {a b : ℕ} (lt : a < b) (k : Fin (r + 1) → X) :
    biasOf g h a b k = ∑ i ∈ Ico a b, 2 / Fintype.card X * (biasOf g h a i k * (word g).chains h k i b) :=
  (bias_of_lt lt).trans (sum_congr rfl fun i _ => by rw [biasOf]; ring)

theorem biasOf_shift {a b t : ℕ} (ab : a ≤ b) (le : b ≤ t) (near : t ≤ a + r) (c : X) (k : Fin (r + 1) → X) :
    biasOf g h a b (shift t c k) = biasOf g h a b k := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    obtain rfl | lt := ab.eq_or_lt
    · simp [biasOf]
    rw [biasOf_of_lt g lt, biasOf_of_lt g lt]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨ai, ib⟩ := mem_Ico.1 hi
    rw [ih i ib ai (by omega), chains_shift g le (by omega)]

/-- The number of ways to cut `d` positions into arcs, each arc counting twice. -/
def cuts (d : ℕ) : ℝ := if d = 0 then 1 else 2 * 3 ^ (d - 1)

theorem sum_cuts (d : ℕ) : ∑ i ∈ range (d + 1), cuts i = 3 ^ d := by
  induction d with
  | zero => simp [cuts]
  | succ d ih =>
    rw [sum_range_succ, ih, cuts, ite_eq_right d.succ_ne_zero, Nat.add_sub_cancel]
    ring

section
variable {q : ℕ → ℕ} (c : Consistent ω h) (small : ∀ t, #(table h ((word g).letter t)) ≤ q t)
include c small

/-- A chain and a known entry are linked by one value of the next round key. -/
theorem sum_chains_shift {i t : ℕ} (le : i ≤ t) (near : t ≤ i + r) (k : Fin (r + 1) → X) :
    ∑ a, (word g).chains h (shift t a k) i (t + 1 + 1) ≤ q (t + 1) * (word g).chains h k i (t + 1) := by
  let next := inputs (table h ((word g).letter (t + 1)))
  let reached := ends ((word g).edges h k) i (t + 1)
  have each (a : X) : (word g).chains h (shift t a k) i (t + 1 + 1) ≤ #{u ∈ next | u - a ∈ reached} := by
    refine card_le_of_paths (i := i) (j := t + 1 + 1) (s := i) (t := t + 1)
      (fun s _ _ => (word g).isPartialPerm_edges (shift t a k) c s) (by omega) (by omega) fun x hx => ?_
    obtain ⟨p, path, start⟩ := mem_starts.1 hx
    refine ⟨p, path, start, mem_filter.2 ⟨mem_inputs.2 ⟨_, mem_linked.1 (path (t + 1) (by omega) (by omega))⟩,
      mem_ends_succ (mem_ends.2 ⟨p, fun s hi lt => ?_, rfl⟩) (mem_linked.2 ?_)⟩⟩
    · simpa only [Word.edges, link_shift g lt (show t ≤ s + r by omega)] using path s hi (by omega)
    · simpa only [link_shift_self] using mem_linked.1 (path t le (by omega))
  calc _ ≤ ∑ a, #{u ∈ next | u - a ∈ reached} := sum_le_sum fun a _ => each a
    _ = ∑ _u ∈ next, #reached := by
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun u _ =>
        (Equiv.sum_comp (Equiv.subLeft u) fun v => if v ∈ reached then 1 else 0).trans (by simp)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul (card_image_le.trans (small _))
        (card_ends_le (fun s _ _ => (word g).isPartialPerm_edges k c s) (by omega))

/-- Every link of a chain holds with probability `q / N`, independently of anything that does not involve its key. -/
theorem ex_mul_chains_le {F : (Fin (r + 1) → X) → ℝ} (nonneg : ∀ k, 0 ≤ F k) {i t : ℕ} (le : i ≤ t) (near : t ≤ i + r)
    (blind : ∀ s, i ≤ s → s < t → ∀ a k, F (shift s a k) = F k) :
    ((unif _).ex fun k => F k * (word g).chains h k i (t + 1)) ≤
      (unif _).ex F * (Fintype.card X * ∏ s ∈ Ico i (t + 1), (q s / Fintype.card X : ℝ)) := by
  induction t, le using Nat.le_induction with
  | base =>
    rw [Nat.Ico_succ_singleton, prod_singleton, mul_div_cancel₀ _ (Nat.cast_pos.2 Fintype.card_pos).ne', ← Law.ex_mul_const]
    exact Law.ex_mono _ fun k => mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (((word g).chains_le_card_table k i.lt_succ_self).trans (small _))) (nonneg k)
  | succ t le ih =>
    have fresh (a : X) : ((unif _).ex fun k => F k * (word g).chains h (shift t a k) i (t + 1 + 1)) =
        (unif _).ex fun k => F k * (word g).chains h k i (t + 1 + 1) := by
      rw [← ex_unif_comp (e := shift t a) (law_add_right _) fun k => F k * (word g).chains h k i (t + 1 + 1)]
      simp only [blind t le t.lt_succ_self]
    calc _ = (unif _).ex fun k => (unif X).ex fun a => F k * (word g).chains h (shift t a k) i (t + 1 + 1) := by
          rw [Law.ex_comm]
          simp only [fresh, Law.ex_const]
      _ ≤ (unif _).ex fun k => F k * (q (t + 1) * (word g).chains h k i (t + 1) / Fintype.card X) :=
        Law.ex_mono _ fun k => by
          rw [Law.ex_const_mul, ex_unif]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (nonneg k)
          exact_mod_cast sum_chains_shift g c small le (by omega) k
      _ = ((unif _).ex fun k => F k * (word g).chains h k i (t + 1)) * (q (t + 1) / Fintype.card X) := by
          rw [← Law.ex_mul_const]
          exact Law.ex_congr _ fun k => by ring
      _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_right (ih (by omega) fun s hi lt => blind s hi (by omega)) (by positivity)).trans_eq ?_
          rw [prod_Ico_succ_top (b := t + 1) (by omega)]
          ring

theorem ex_biasOf_mul_chains_le {a i t : ℕ} (ai : a ≤ i) (le : i ≤ t) (near : t ≤ a + r) :
    ((unif _).ex fun k => biasOf g h a i k * (word g).chains h k i (t + 1)) ≤
      cuts (i - a) * (Fintype.card X * ∏ s ∈ Ico a (t + 1), (q s / Fintype.card X : ℝ)) := by
  have pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  induction i using Nat.strong_induction_on generalizing t with
  | _ i ih =>
    have first : (unif _).ex (biasOf g h a i) ≤ cuts (i - a) * ∏ s ∈ Ico a i, (q s / Fintype.card X : ℝ) := by
      obtain rfl | lt := ai.eq_or_lt
      · exact Law.ex_le_const _ fun k => by simp [biasOf, cuts]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
      rw [Law.ex_congr _ (biasOf_of_lt g lt), Law.ex_sum]
      simp only [Law.ex_const_mul]
      refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ih j (mem_Ico.1 hj).2 (mem_Ico.1 hj).1
        (Nat.le_of_lt_succ (mem_Ico.1 hj).2) (by omega)) (by positivity)).trans_eq ?_
      rw [← mul_sum, ← sum_mul, sum_Ico_eq_sum_range, add_assoc]
      simp only [Nat.add_sub_cancel_left, sum_cuts]
      rw [cuts, ite_eq_right d.succ_ne_zero, Nat.add_sub_cancel]
      field_simp
    calc _ ≤ _ := ex_mul_chains_le g c small (F := biasOf g h a i) (fun k => bias_nonneg (fun _ _ => by positivity) a i) le
          (by omega) fun s hi lt => biasOf_shift g ai hi (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_right first (mul_nonneg pos.le (prod_nonneg fun _ _ => by positivity))
      _ = _ := by rw [← prod_Ico_consecutive _ ai (by omega : i ≤ t + 1)]; ring

end

/-- The bound, as long as the ratio lemma applies. -/
theorem Adv_le_of_few (half : 2 * (qe + qp) ≤ Fintype.card X) :
    Adv (unif _) (fun k => sequential (links g k)) qe qp ≤ qe * (4 * qp / Fintype.card X) ^ r := by
  have pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  refine Adv_le_of_deficit fun D hD => Law.ex_le_const _ fun ω => ?_
  have c := consistent_history D ω
  have turn (a : ℕ) : Fintype.card X * ∏ s ∈ Ico a (a + (r + 1)), (budgets qe qp ((word g).letter s).1 / Fintype.card X : ℝ) =
      qe * (qp / Fintype.card X) ^ r := by
    rw [prod_div_distrib, ← Nat.cast_prod, prod_budgets_cycle, prod_const, Nat.card_Ico, Nat.add_sub_cancel_left, div_pow,
      pow_succ]
    push_cast
    field_simp
  have geometric (r : ℕ) : ∑ b ∈ range (r + 1), (3 : ℝ) ^ b ≤ 4 ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, pow_succ, pow_succ]
      linarith [pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 4) r]
  calc _ ≤ (unif _).ex fun k => ∑ b ∈ range (r + 1), ∑ a ∈ range (b + 1),
          biasOf g (history D ω) a b k * (word g).chains (history D ω) k b (a + r + 1) :=
        Law.ex_mono _ fun k => (deficit_le_chains (links g) k c fun i =>
          (Nat.mul_le_mul_left 2 (add_le_add (hD.card_table_le _ _) (hD.card_table_le _ _))).trans half).trans_eq
          (sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_comm _ _)
    _ ≤ ∑ b ∈ range (r + 1), ∑ a ∈ range (b + 1), cuts (b - a) * (qe * (qp / Fintype.card X) ^ r) := by
        simp only [Law.ex_sum]
        exact sum_le_sum fun b hb => sum_le_sum fun a ha =>
          (ex_biasOf_mul_chains_le g c (fun t => hD.card_table_le ω ((word g).letter t)) (mem_range_succ_iff.1 ha)
            ((mem_range_succ_iff.1 hb).trans (Nat.le_add_left r a)) le_rfl).trans_eq (congrArg _ (turn a))
    _ = (∑ b ∈ range (r + 1), (3 : ℝ) ^ b) * (qe * (qp / Fintype.card X) ^ r) := by
        simp only [← sum_mul]
        exact congrArg (· * _) (sum_congr rfl fun b _ => (sum_range_reflect cuts (b + 1)).trans (sum_cuts b))
    _ ≤ 4 ^ r * (qe * (qp / Fintype.card X) ^ r) := mul_le_mul_of_nonneg_right (geometric r) (by positivity)
    _ = _ := by rw [mul_div_assoc, mul_pow]; ring

/-- Given the codebook and the last round key, what is left is a cipher with one round fewer and independent keys. -/
theorem Adv_le_of_many (g : Fin (r + 1 + 1) → Perm X) (half : 2 * (qp + qp) ≤ Fintype.card X) :
    Adv (unif _) (fun k => sequential (links g k)) qe qp ≤ qp * (4 * qp / Fintype.card X) ^ r := by
  refine (Adv_le_codebook _ (links g)).trans (Law.ex_le_const _ fun F => ?_)
  have split : unif (Fin (r + 1 + 1) → X) = (unif X).bind fun last => (unif (Fin (r + 1) → X)).map (Fin.snoc · last) :=
    Law.ext' fun φ => by
      rw [unif_pi, Law.pi_finSnoc, unif_pi]
      exact Law.ex_comm _ (unif X) fun (k : Fin (r + 1) → X) last => φ (Fin.snoc k last)
  rw [split]
  refine (Adv_bind_le _ _).trans (Law.ex_le_const _ fun last => ?_)
  obtain ⟨g', shorter⟩ : ∃ g', ∀ k : Fin (r + 1) → X, absorb F (links g (Fin.snoc k last)) = links g' k :=
    ⟨absorb F (links g (Fin.snoc 0 last)), fun k => funext fun i => by simp [absorb, links, mul_assoc]⟩
  simpa only [Adv_map, shorter] using Adv_le_of_few g' half

end Independent

open Independent in
theorem independent_keys_are_secure : IndependentKeysAreSecure := fun n r qe qp => by
  have size : Fintype.card (Block n) = 2 ^ n := by simp
  obtain rfl | some := qe.eq_zero_or_pos
  · simp [Adv_zero]
  rw [show keyAlternating = fun k : Fin (r + 1) → Block n => sequential (links 1 k) from funext keyAlternating_eq_sequential]
  refine Adv_le_of_lt_one fun lt => ?_
  have useful : (4 * qp / 2 ^ n : ℝ) ^ r < 1 := (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 some)).trans_lt lt
  have quarter : 4 * qp ≤ 2 ^ n := not_lt.1 fun many =>
    not_le.2 useful (one_le_pow₀ ((one_le_div (by positivity)).2 (by exact_mod_cast many.le)))
  obtain few | many := le_total (4 * qe) (2 ^ n)
  · exact (Adv_le_of_few 1 (by omega)).trans_eq (by simp)
  obtain _ | r := r
  · simp at useful
  calc _ ≤ _ := Adv_le_of_many 1 (by omega)
    _ = 2 ^ n / 4 * (4 * qp / 2 ^ n : ℝ) ^ (r + 1) := by rw [size, pow_succ]; push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀' four_pos).2 (by exact_mod_cast many)) (by positivity)

/-- For three rounds the bound is `64 q⁴ / N³`. -/
theorem withstands_independentKeys {n e : ℕ} {bits : ℝ} (h : bits * 4 + (6 + e) ≤ n * 3) :
    Withstands (independentKeys n 3) bits (1 / 2 ^ e) := fun q hq => by
  have room := Real.rpow_le_rpow_of_exponent_le one_le_two
    (show bits * (4 : ℕ) + (6 + e : ℕ) ≤ (n * 3 : ℕ) by push_cast; exact h)
  rw [Real.rpow_add two_pos, Real.rpow_mul_natCast zero_le_two, Real.rpow_natCast, Real.rpow_natCast] at room
  calc _ ≤ _ := independent_keys_are_secure n 3 q q
    _ = (q ^ 4 * 2 ^ (6 + e) / 2 ^ (n * 3) : ℝ) / 2 ^ e := by rw [pow_add, pow_mul, div_pow]; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (div_le_one_of_le₀ (le_trans (by gcongr) room) (by positivity)) (by positivity)

theorem real_block_sizes_for_independent_keys : RealBlockSizesForIndependentKeys := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [pow_one] using withstands_independentKeys (n := 128) (e := 1) (bits := 94.2) (by norm_num)
  · exact withstands_independentKeys (by norm_num)
  · simpa only [pow_one] using withstands_independentKeys (n := 256) (e := 1) (bits := 190.2) (by norm_num)
  · exact withstands_independentKeys (by norm_num)

end OneKey
