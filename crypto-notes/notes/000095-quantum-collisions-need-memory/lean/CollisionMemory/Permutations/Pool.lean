import CollisionMemory.Permutations.Labels

/-!
# Step 3, inside one pool

There are `4w` positions with values in a pool `V` of `5w` values. They start with distinct values, and we want to form `w`
pairs. A pair is cheap only among many free positions. So we free `w` positions, form the pairs, and fix the free positions
again.
-/

noncomputable section
namespace CollisionMemory
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {a : Multiset V → ℝ} {w t r : ℕ} {ζ : ℝ}

/-- The acceptance probability `a`, as a function of the values in the pool, obeys the bound for one hybrid step. -/
structure Pool (a : Multiset V → ℝ) (w : ℕ) (ζ : ℝ) : Prop where
  card : Fintype.card V = 5 * w
  nonneg : 0 ≤ ζ
  blind : IgnoresLabels a
  step : ∀ r ≤ w, ∀ m : Multiset V, Multiset.card m + r + 2 = 4 * w → ∀ (C : Finset V) (hC : C.Nonempty),
    #C / Fintype.card V * ((r + 1) * |pairEffect (unifOn C hC) (withFree (unif V) r a) m|) ≤ ζ / 50

/-- The paper's `x(t, r)`: there are `t` pairs and `r` free positions, and the other values are taken once. -/
def hybrid (a : Multiset V → ℝ) (w t r : ℕ) : ℝ := profile (withFree (unif V) r a) t (4 * w - t - r)

namespace Pool

/-- **Claim 9.6.** A step is cheap if at least `w` values can serve for it. -/
theorem cheap (pool : Pool a w ζ) (hr : r ≤ w) {m : Multiset V} (total : Multiset.card m + r + 2 = 4 * w) {C : Finset V}
    {hC : C.Nonempty} (two : 2 ≤ #C) (many : w ≤ #C) {x : ℝ}
    (effect : pairEffect (unifOn C hC) (withFree (unif V) r a) m = (1 - 1 / #C) * x) : (r + 1) * |x| ≤ ζ / 5 := by
  have card := pool.card
  have bound := pool.step r hr m total C hC
  rw [effect] at bound
  have share : (1 / 5 : ℝ) ≤ #C / Fintype.card V := by
    have : (Fintype.card V : ℝ) ≤ 5 * #C := by exact_mod_cast (by omega : Fintype.card V ≤ 5 * #C)
    exact (le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).2 (by linarith)
  have := (mul_le_mul_of_nonneg_right share (by positivity)).trans bound
  refine (mul_le_mul_of_nonneg_left (abs_le_two_mul_abs two x) (by positivity)).trans ?_
  linarith

/-- The change of multiplicities `(1, 1) → (2, 0)`. -/
theorem add_pair (pool : Pool a w ζ) (hr : r ≤ w) (room : 2 * t + r + 2 ≤ 4 * w) :
    (r + 1) * |hybrid a w (t + 1) r - hybrid a w t r| ≤ ζ / 5 := by
  have card := pool.card
  obtain ⟨P, Q, sub, -, rfl, size⟩ := exists_nested (s := (univ : Finset V)) (p := t) (q := 4 * w - t - r - 2) (by omega)
    (by rw [card_univ]; omega)
  have rest := card_add_card_compl Q
  have two : 2 ≤ #Qᶜ := by omega
  rw [hybrid, hybrid, show 4 * w - (#P + 1) - r = #Q + 1 by omega, show 4 * w - #P - r = #Q + 2 by omega]
  exact pool.cheap hr (m := P.val + Q.val) (by rw [Multiset.card_add, card_val, card_val]; omega) two (by omega)
    ((pool.blind.withFree r).pairEffect_unused (card_pos.1 (two_pos.trans_le two)) two sub fun _ => mem_compl.1)

/-- The change of multiplicities `(2, 2) → (3, 1)`. -/
theorem add_triple (pool : Pool a w ζ) (hr : r < w) {P Q : Finset V} (sub : P ⊆ Q) (few : #P ≤ w)
    (total : #P + #Q + r + 1 = 4 * w) {y : V} (twice : y ∈ P) :
    (r + 1) * |withFree (unif V) r a (y ::ₘ (P.val + Q.val)) - profile (withFree (unif V) r a) (#P + 1) #Q| ≤ ζ / 5 := by
  obtain ⟨y', old, once⟩ := exists_mem_notMem_of_card_lt_card (show #P < #Q by omega)
  have hy : y ∈ Q \ P.erase y := by simp [sub twice]
  have hy' : y' ∈ Q \ P.erase y := by simp [old, once]
  have fewer := card_erase_add_one twice
  have singles := card_sdiff_add_card_eq_card ((erase_subset y P).trans sub)
  have effect := (pool.blind.withFree r).pairEffect_eq ⟨y, hy⟩ (m := (P.erase y).val + Q.val) (k := 1) (fun v hv => by
    rw [Multiset.count_add, Multiset.count_eq_zero.2 (mem_sdiff.1 hv).2, Multiset.count_eq_one_of_mem Q.nodup (mem_sdiff.1 hv).1])
    hy hy' (ne_of_mem_of_not_mem twice once)
  have back : y ::ₘ ((P.erase y).val + Q.val) = P.val + Q.val := by
    rw [← Multiset.cons_add, erase_val, Multiset.cons_erase twice]
  rw [Multiset.cons_swap y y', back, (pool.blind.withFree r).cons_single sub old once] at effect
  exact pool.cheap hr.le (m := (P.erase y).val + Q.val) (C := Q \ P.erase y)
    (by rw [Multiset.card_add, card_val, card_val]; omega) (by omega) (by omega) effect

/-- A freed position may hit an unused value, a single value or a pair. That takes none, one or both of the two changes. -/
theorem free_one (pool : Pool a w ζ) (ht : t ≤ w) (hr : r < w) :
    (r + 1) * |hybrid a w t (r + 1) - hybrid a w t r| ≤ 2 * ζ / 5 := by
  have card := pool.card
  have ζ0 := pool.nonneg
  have r0 : (0 : ℝ) < r + 1 := by positivity
  obtain ⟨P, Q, sub, -, rfl, size⟩ := exists_nested (s := (univ : Finset V)) (p := t) (q := 4 * w - t - (r + 1)) (by omega)
    (by rw [card_univ]; omega)
  have pair := pool.add_pair hr.le (t := #P) (by omega)
  rw [hybrid, show 4 * w - (#P + 1) - r = #Q by omega] at pair
  rw [hybrid, ← size, ← (pool.blind.withFree (r + 1)).eq_profile sub, withFree_succ, ← le_div_iff₀' r0]
  refine Law.abs_ex_sub_const_le _ fun y => (le_div_iff₀' r0).2 ?_
  by_cases twice : y ∈ P
  · refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (profile (withFree (unif V) r a) (#P + 1) #Q) _) r0.le).trans ?_
    linarith [pool.add_triple hr sub ht (by omega) twice]
  by_cases once : y ∈ Q
  · rw [(pool.blind.withFree r).cons_single sub once twice]
    linarith
  · rw [(pool.blind.withFree r).cons_new sub once, hybrid, show 4 * w - #P - r = #Q + 1 by omega, sub_self, abs_zero]
    linarith

/-- The path `(0, 0) → (0, w) → (w, w) → (w, 0)`. -/
theorem add_pairs (pool : Pool a w ζ) {M : ℕ} (large : 16 ≤ M) (hw : w ≤ M) :
    |profile a w (3 * w) - profile a 0 (4 * w)| ≤ ζ * Real.logb 2 M := by
  have ζ0 := pool.nonneg
  have w0 : (0 : ℝ) < w + 1 := by positivity
  have free {t : ℕ} (ht : t ≤ w) := abs_sub_le_logb (x := hybrid a w t) (c := 2 * ζ / 5) (by linarith) large hw
    fun r hr => pool.free_one ht hr
  have middle : |hybrid a w 0 w - hybrid a w w w| ≤ ζ / 5 := by
    refine (dist_le_range_sum_of_dist_le (f := (hybrid a w · w)) (d := fun _ => ζ / 5 / (w + 1)) w fun {t} ht =>
      (abs_sub_comm _ _).trans_le ((le_div_iff₀' w0).2 (pool.add_pair le_rfl (by omega)))).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ w0]
    linarith
  have start : profile a 0 (4 * w) = hybrid a w 0 0 := by rw [hybrid, withFree_zero]; rfl
  have finish : profile a w (3 * w) = hybrid a w w 0 := by rw [hybrid, withFree_zero]; exact congrArg _ (by omega)
  have up := abs_le.1 (free (Nat.zero_le w))
  have down := abs_le.1 (free le_rfl)
  have across := abs_le.1 middle
  have log := mul_le_mul_of_nonneg_left (four_le_logb large) ζ0
  rw [start, finish, abs_le]
  constructor <;> linarith [up.1, up.2, down.1, down.2, across.1, across.2]

end Pool
end CollisionMemory
