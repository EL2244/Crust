import Garbling.Common.Tables

/-! # Garbled circuits do not collide and cannot be guessed -/

noncomputable section
namespace Garbling
open Cryptography Classical

variable {α : Type} {mode : Mode} {s : Finset Query} {x : ℕ}

theorem Answer.word_ne_error {k : ℕ} (w : Word k) : Answer.word w ≠ .error := fun h => nomatch h

theorem Answer.word_injective {k : ℕ} : Function.Injective (Answer.word (n := k)) := fun _ _ h =>
  List.ofFn_injective (Answer.bits.inj h)

/-- A garbling takes any given value with probability at most `2 ^ (-4u)`. -/
theorem pr_garble_eq_le (z : LabeledCircuit) (r : Answer) :
    ((tableOn mode s).pr fun H => H (.garble z) = r ∧ r ≠ .error) ≤ 1 / (2 ^ z.shape.u) ^ 4 := by
  by_cases mem : .garble z ∈ s
  · have uniform : entry mode (.garble z) = law (Answer.word (n := 4 * z.shape.u)) := by cases mode <;> rfl
    rw [Law.pr_eq, ex_tableOn_apply mem fun a => if a = r ∧ r ≠ .error then 1 else 0, ← Law.pr_eq, uniform, pr_law]
    by_cases h : ∃ w : Word (4 * z.shape.u), .word w = r
    · obtain ⟨w, rfl⟩ := h
      refine (Law.pr_mono _ fun _ h => Answer.word_injective h.1).trans_eq ?_
      rw [pr_unif_eq, ← pow_mul, Nat.mul_comm z.shape.u]; simp
    · exact (Law.pr_eq_zero _ fun w e => h ⟨w, e.1⟩).le.trans (by positivity)
  · refine (Law.pr_eq_zero_iff.2 fun H hH h => h.2 (h.1.symm.trans ?_)).le.trans (by positivity)
    simpa only [ite_eq_right mem] using mem_support_tableOn.1 hH (.garble z)

/-- The union bound over the circuits of one shape. -/
theorem pr_exists_circuit_le (μ : Law α) {τ : Shape} {E : LabeledCircuit → α → Prop} {p : ℝ} (nonneg : 0 ≤ p)
    (h : ∀ z, z.shape = τ → μ.pr (E z) ≤ p) : (μ.pr fun a => ∃ z ∈ circuitsOf τ, E z a) ≤ 2 ^ τ.u * p :=
  (μ.pr_exists_mem_le_card_mul _ fun z hz => h z (mem_circuitsOf.1 hz)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_circuitsOf_le τ) nonneg)

/-- One shape has a collision with probability at most `2 ^ (-2u)`. -/
theorem pr_collision_shape_le (τ : Shape) : ((tableOn mode s).pr fun H => ∃ z ∈ circuitsOf τ, ∃ z' ∈ circuitsOf τ,
    z ≠ z' ∧ H (.garble z) = H (.garble z') ∧ H (.garble z') ≠ .error) ≤ 1 / (2 ^ τ.u) ^ 2 := by
  refine le_trans (b := 2 ^ τ.u * (2 ^ τ.u * (1 / (2 ^ τ.u) ^ 4))) ?_ (le_of_eq (by field_simp))
  refine pr_exists_circuit_le _ (by positivity) fun z hz => pr_exists_circuit_le _ (by positivity) fun z' _ => ?_
  by_cases ne : z = z'
  · exact (Law.pr_eq_zero _ fun H h => h.1 ne).le.trans (by positivity)
  have fresh := (reads_run (.query (.garble z'))).ex_resample (mode := mode) (s := s) fun r H =>
    if z ≠ z' ∧ H (.garble z) = r ∧ r ≠ .error then 1 else 0
  simp only [← Law.pr_eq] at fresh
  refine fresh.ge.trans (Law.ex_le_const _ fun H =>
    le_trans (Law.pr_mono _ fun H' h => ?_) (hz ▸ pr_garble_eq_le z (H (.garble z'))))
  simpa [Finset.piecewise, ne] using h

/-- There are few shapes of each size. -/
theorem sum_shapes_le (t : Finset Shape) : ∑ τ ∈ t, 1 / (τ.u : ℝ) ^ 6 ≤ 2 := by
  have few (U : ℕ) : (t.filter (·.u = U)).card ≤ U ^ 4 :=
    (Finset.card_le_card fun τ hτ => mem_shapesUpTo.2 (Finset.mem_filter.1 hτ).2.le).trans (card_shapesUpTo_le U)
  rw [Finset.sum_comp (fun U : ℕ => 1 / (U : ℝ) ^ 6) Shape.u]
  calc _ ≤ ∑ U ∈ t.image Shape.u, U ^ 4 • (1 / (U : ℝ) ^ 6) :=
        Finset.sum_le_sum fun U _ => nsmul_le_nsmul_left (by positivity) (few U)
    _ = ∑ U ∈ t.image Shape.u, 1 / (U : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun U _ => by rw [nsmul_eq_mul, Nat.cast_pow]; field_simp
    _ ≤ Real.pi ^ 2 / 6 := sum_le_hasSum _ (fun _ _ => by positivity) hasSum_zeta_two
    _ ≤ 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]

/-- The event (Collision) does not occur: different circuits of a large shape have different garblings. For `x = 0`
every shape is large, and this is what Section 7.2 calls collision-free. -/
def CollisionFree (x : ℕ) (H : Table) : Prop :=
  ∀ z z' : LabeledCircuit, z.shape.Large x → z.shape = z'.shape → H (.garble z) = H (.garble z') →
    H (.garble z) ≠ .error → z = z'

theorem CollisionFree.unique {H : Table} (h : CollisionFree x H) {e : GarbledPair} {z z' : LabeledCircuit}
    (large : e.shape.Large x) (hz : e.ValidFor H z) (hz' : e.ValidFor H z') : z = z' :=
  h z z' (hz.shape_eq ▸ large) (hz.shape_eq.symm.trans hz'.shape_eq) (hz.answer_eq.trans hz'.answer_eq.symm)
    (by rw [hz.answer_eq]; exact Answer.word_ne_error _)

theorem pr_collision_le_explicit (pos : 0 < x) : (tableOn mode s).pr (¬CollisionFree x ·) ≤ 10 ^ 30 / (x : ℝ) ^ 10 := by
  obtain ⟨c, hc, modest⟩ : ∃ c, (∀ U : ℕ, U ^ 18 ≤ c * 2 ^ U) ∧ c * 2 ≤ 10 ^ 30 := ⟨_, pow_le_mul_two_pow 18, by decide⟩
  let shapes := (shapesUpTo (∑ q ∈ s, q.length)).filter (·.Large x)
  have each : ∀ τ ∈ shapes, (1 / (2 ^ τ.u) ^ 2 : ℝ) ≤ c / (x : ℝ) ^ 10 * (1 / (τ.u : ℝ) ^ 6) := fun τ hτ => by
    have large : x ^ 6 < 2 ^ τ.u := (Finset.mem_filter.1 hτ).2
    have : 0 < τ.u := by have := τ.four_le_u; omega
    have : x ^ 10 * τ.u ^ 6 ≤ c * (2 ^ τ.u) ^ 2 := (Nat.pow_le_pow_iff_left (n := 3) (by decide)).1 <|
      calc (x ^ 10 * τ.u ^ 6) ^ 3 = (x ^ 6) ^ 5 * τ.u ^ 18 := by ring
        _ ≤ (2 ^ τ.u) ^ 5 * (c ^ 3 * 2 ^ τ.u) := Nat.mul_le_mul (Nat.pow_le_pow_left large.le 5)
          ((hc _).trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) c)))
        _ = (c * (2 ^ τ.u) ^ 2) ^ 3 := by generalize 2 ^ τ.u = y; ring
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_one]
    exact_mod_cast this
  calc _ ≤ (tableOn mode s).pr fun H => ∃ τ ∈ shapes, ∃ z ∈ circuitsOf τ, ∃ z' ∈ circuitsOf τ,
          z ≠ z' ∧ H (.garble z) = H (.garble z') ∧ H (.garble z') ≠ .error := by
        refine Law.pr_mono_support _ fun H hH bad => ?_
        simp only [CollisionFree, not_forall] at bad
        obtain ⟨z, z', large, shape, same, real, ne⟩ := bad
        have mem : .garble z ∈ s :=
          by_contra fun h => real (by simpa only [ite_eq_right h] using mem_support_tableOn.1 hH (.garble z))
        have : 4 * z.shape.u ≤ _ := Finset.single_le_sum (f := Query.length) (fun _ _ => Nat.zero_le _) mem
        exact ⟨z.shape, Finset.mem_filter.2 ⟨mem_shapesUpTo.2 (le_trans (by omega) this), large⟩,
          z, mem_circuitsOf.2 rfl, z', mem_circuitsOf.2 shape.symm, ne, same, same ▸ real⟩
    _ ≤ ∑ τ ∈ shapes, c / (x : ℝ) ^ 10 * (1 / (τ.u : ℝ) ^ 6) :=
      (Law.pr_exists_mem_le _ _ _).trans (Finset.sum_le_sum fun τ hτ => (pr_collision_shape_le τ).trans (each τ hτ))
    _ ≤ c / (x : ℝ) ^ 10 * 2 := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_shapes_le _) (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast modest) (by positivity)

/-- The event (Collision) of Lemma 6.3 has probability `O(x ^ (-10))`. -/
theorem pr_collision_le : ∃ c : ℕ, ∀ mode s x, 0 < x → (tableOn mode s).pr (¬CollisionFree x ·) ≤ c / (x : ℝ) ^ 10 :=
  ⟨10 ^ 30, fun _ _ _ pos => (pr_collision_le_explicit pos).trans_eq (by norm_num)⟩

/-- A fixed string is almost never the garbling of a circuit of a large shape. -/
theorem pr_preimage_le_of_large (pos : 0 < x) {τ : Shape} (large : τ.Large x) {r : Answer} (ne : r ≠ .error) :
    ((tableOn mode s).pr fun H => ∃ z : LabeledCircuit, z.shape = τ ∧ H (.garble z) = r) ≤ 1 / (x : ℝ) ^ 18 := by
  have large : (x : ℝ) ^ 6 ≤ 2 ^ τ.u := by exact_mod_cast le_of_lt large
  calc _ ≤ (tableOn mode s).pr fun H => ∃ z ∈ circuitsOf τ, H (.garble z) = r ∧ r ≠ .error :=
        Law.pr_mono _ fun H ⟨z, shape, h⟩ => ⟨z, mem_circuitsOf.2 shape, h, ne⟩
    _ ≤ 2 ^ τ.u * (1 / (2 ^ τ.u) ^ 4) := pr_exists_circuit_le _ (by positivity) fun z hz => hz ▸ pr_garble_eq_le z _
    _ = 1 / (2 ^ τ.u) ^ 3 := by field_simp
    _ ≤ 1 / ((x : ℝ) ^ 6) ^ 3 := by gcongr
    _ = _ := by rw [← pow_mul]

theorem pr_preimage_le (pos : 0 < x) (τ : Shape) (r : Answer) :
    ((tableOn mode s).pr fun H => τ.Large x ∧ r ≠ .error ∧ ∃ z : LabeledCircuit, z.shape = τ ∧ H (.garble z) = r) ≤
      1 / (x : ℝ) ^ 18 := by
  by_cases h : τ.Large x ∧ r ≠ .error
  · exact (Law.pr_mono _ fun H h => h.2.2).trans (pr_preimage_le_of_large pos h.1 h.2)
  · exact (Law.pr_eq_zero _ fun H bad => h ⟨bad.1, bad.2.1⟩).le.trans (by positivity)

/-- A fixed garbled pair of a large shape is almost never valid. -/
theorem pr_valid_le (pos : 0 < x) (e : GarbledPair) :
    ((tableOn mode s).pr fun H => e.shape.Large x ∧ ∃ z, e.ValidFor H z) ≤ 1 / (x : ℝ) ^ 18 := by
  by_cases large : e.shape.Large x
  · exact (Law.pr_mono _ fun H ⟨_, z, h⟩ => ⟨z, h.shape_eq.symm, h.answer_eq⟩).trans
      (pr_preimage_le_of_large pos large (Answer.word_ne_error e.circuit))
  · exact (Law.pr_eq_zero _ fun H h => large h.1).le.trans (by positivity)

/-- The event (Guess): a procedure names `k` garbled pairs, and one of them is valid for a circuit whose garbling it has
not read. -/
theorem Reads.pr_guess_le {pairs : Table → Finset GarbledPair} {read : Table → Finset Query} (h : Reads pairs read)
    (pos : 0 < x) {k : ℕ} (few : ∀ H, (pairs H).card ≤ k) :
    ((tableOn mode s).pr fun H => ∃ e ∈ pairs H, e.shape.Large x ∧ ∃ z, .garble z ∉ read H ∧ e.ValidFor H z) ≤
      k / (x : ℝ) ^ 18 := by
  have fresh := h.ex_refresh (mode := mode) (s := s) fun E H =>
    if ∃ e ∈ E, e.shape.Large x ∧ ∃ z, e.ValidFor H z then 1 else 0
  simp only [← Law.pr_eq] at fresh
  refine le_trans ?_ (fresh.le.trans (Law.ex_le_const _ fun H => ?_))
  · rw [Law.pr_eq]
    refine Law.ex_mono _ fun H => ?_
    split_ifs with bad
    · obtain ⟨e, mem, large, z, unread, valid⟩ := bad
      exact (Law.pr_eq_one _ fun H' =>
        ⟨e, mem, large, z, by simpa only [GarbledPair.ValidFor, Finset.piecewise, ite_eq_right unread] using valid⟩).ge
    · exact Law.pr_nonneg _ _
  · refine (Law.pr_exists_mem_le_card_mul _ _ fun e _ => pr_valid_le pos e).trans ?_
    rw [mul_one_div]; gcongr; exact few H

end Garbling
