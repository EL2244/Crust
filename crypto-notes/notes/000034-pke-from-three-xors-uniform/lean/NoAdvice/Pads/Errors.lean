import NoAdvice.Pads.Splitting

/-! # Splitting the errors

The entries that a generator gets wrong form an array with few ones on every subcube. We number the ones of each
subcube. The table of the j-th ones has at most one 1 on each subcube, so it is a product across any partition of the
directions. Giving each such term its own partition makes all the mixed products remainders. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.Keys.Node Pke.BiasedNoise.Node Pke.LocalGenerators.Nd Unif Finset Function

section OneTable
variable {n : ℕ} {G W : Finset (Fin n)} {T : Table (Fin n)}

/-- The sum of a table along the directions W. -/
def sumAlong (W : Finset (Fin n)) (T : Table (Fin n)) : Table (Fin n) := fun x => ∑ d ∈ inside W, T (x + d)

theorem sumAlong_mem {Y : Finset (Fin n)} (h : T ∈ Bl Y) : sumAlong W T ∈ Bl Y := fun _ _ same =>
  sum_congr rfl fun d _ => h _ _ fun c out => congrArg (· + d c) (same c out)

/-- A table with at most one 1 on each subcube is a product across any partition of the directions. -/
theorem sumAlong_mul_sumAlong (sub : W ⊆ G) (single : ∀ x x', (∀ c ∉ G, x c = x' c) → T x ≠ 0 → T x' ≠ 0 → x = x') :
    sumAlong W T * sumAlong (G \ W) T = T := by
  funext x
  rw [Pi.mul_apply, sumAlong, sumAlong, sum_mul_sum, ← sum_product', sum_eq_single_of_mem (0, 0) (by simp [mem_inside])]
  · simp [(by decide : ∀ y : F2, y * y = y)]
  rintro ⟨d, d'⟩ mem ne
  simp only [mem_product, mem_inside, mem_sdiff] at mem
  by_contra nonzero
  obtain rfl : d = d' := add_left_cancel (single (x + d) (x + d')
    (fun c out => by simp [mem.1 c (_root_.mt (@sub c) out), mem.2 c (_root_.mt And.left out)])
    (left_ne_zero_of_mul nonzero) (right_ne_zero_of_mul nonzero))
  obtain rfl : d = 0 := funext fun c => (Classical.em (c ∈ W)).elim (fun h => mem.2 c fun h' => h'.2 h) (mem.1 c)
  exact ne rfl

/-- The number of ones that come before x on its subcube. -/
def onesBefore (ix : V n → ℕ) (G : Finset (Fin n)) (T : Table (Fin n)) (x : V n) : ℕ :=
  #{y : V n | ((∀ c ∉ G, y c = x c) ∧ T y = 1) ∧ ix y < ix x}

theorem onesBefore_lt {ix : V n → ℕ} {x x' : V n} (same : ∀ c ∉ G, x c = x' c) (one : T x = 1) (lt : ix x < ix x') :
    onesBefore ix G T x < onesBefore ix G T x' :=
  card_lt_card ⟨fun y mem => by
    obtain ⟨⟨cube, one⟩, before⟩ := (mem_filter.1 mem).2
    exact mem_filter.2 ⟨mem_univ _, ⟨fun c out => (cube c out).trans (same c out), one⟩, before.trans lt⟩,
    fun sub => (mem_filter.1 (sub (mem_filter.2 ⟨mem_univ x, ⟨same, one⟩, lt⟩))).2.2.false⟩

end OneTable

variable {α : Type} {e : α → Unif.Tree} {g : ℕ} [NeZero g] {n N w t K : α → ℕ} {A : α → Type} [∀ a, Coded (A a)]
  [∀ a, Fintype (A a)] {Y G : ∀ a, Finset (Fin (n a))} {T : ∀ a, (A a × A a) × V (n a) → F2}

/-- **Lemma 10.2(c).** An array with at most N ones on every subcube splits with a single product. -/
theorem HasPatterns.splits_sparse (patterns : HasPatterns e n g) (two : 2 ≤ g) {col : ∀ a, Fin (n a) → Fin (K a)}
    {S : ∀ a, Unit → Finset (Fin (n a))} (hn : LogSize e n) (hA : Listed e A) (hY : PTime e Y) (hS : PTime e S)
    (hG : PTime e G) (hN : PTime e N) (hw : PTime e w) (ht : PTime e t) (hK : PTime e K) (hcol : PTime e col)
    (hT : PTime e T) (sparse : ∀ a r (x : V (n a)), #{y : V (n a) | (∀ c ∉ G a, y c = x c) ∧ T a (r, y) = 1} ≤ N a)
    (low : ∀ a, Disjoint (Y a) (G a)) (few : ∀ a, Fintype.card (A a × A a) * N a * 2 ^ #(Y a) ≤ 2 ^ w a)
    (small : ∀ a, K a ≤ n a) (long : ∀ a, 4 * g ^ 2 * (w a + g + t a + 1) ≤ K a) :
    Splits e Y S (fun a => thin ∅ (fun _ : Unit => G a) (fun _ => col a) (t a)) T := by
  classical
  have ⟨_, _, _, cube⟩ := hn
  have := hn.words hY
  obtain ⟨ix, hix, -⟩ := cube.exists_equivFin
  have hI : Listed e fun a => (A a × A a) × (Y a → F2) × Fin (N a) := by ptime
  obtain ⟨C, hC, parts⟩ := patterns.exists_parts hn hI hw ht hK
    (fun a => le_trans (by simp [mul_comm, mul_assoc, mul_left_comm]) (few a)) small long
  -- There is one term O for each table, each value of the coordinates in Y and each number of a one.
  let O (a) (i : (A a × A a) × (Y a → F2) × Fin (N a)) : Table (Fin (n a)) :=
    fun x => if T a (i.1, updateFinset x (Y a) i.2.1) = 1 ∧
      onesBefore (fun y => ix a y) (G a) (fun y => T a (i.1, y)) (updateFinset x (Y a) i.2.1) = i.2.2.val then 1 else 0
  have hO : PTime e O := by unfold O onesBefore; ptime [ptime_updateFinset]
  have blind (a i) : O a i ∈ Bl (Y a) := fun x x' same => by
    simp only [O, show updateFinset x (Y a) i.2.1 = updateFinset x' (Y a) i.2.1 from
      funext fun c => dite_congr rfl (fun _ => rfl) (same c)]
  have single (a i) (x x' : V (n a)) (same : ∀ c ∉ G a, x c = x' c) (h : O a i x ≠ 0) (h' : O a i x' ≠ 0) : x = x' := by
    obtain ⟨one, number⟩ := of_not_not (_root_.mt (fun no => ite_eq_right no) h)
    obtain ⟨one', number'⟩ := of_not_not (_root_.mt (fun no => ite_eq_right no) h')
    have cube : ∀ c ∉ G a, updateFinset x (Y a) i.2.1 c = updateFinset x' (Y a) i.2.1 c := fun c out => by
      simp only [updateFinset, same c out]
    have eq : updateFinset x (Y a) i.2.1 = updateFinset x' (Y a) i.2.1 := (ix a).injective (Fin.ext (le_antisymm
      (not_lt.1 fun lt => (onesBefore_lt (fun c out => (cube c out).symm) one' lt).ne (number'.trans number.symm))
      (not_lt.1 fun lt => (onesBefore_lt cube one lt).ne (number.trans number'.symm))))
    refine funext fun c => (Classical.em (c ∈ G a)).elim (fun mem => ?_) (same c)
    simpa [updateFinset, disjoint_right.1 (low a) mem] using congrFun eq c
  have sum (a x y) : ∑ i : (A a × A a) × (Y a → F2) × Fin (N a), agree (i.1.1 = x ∧ i.1.2 = y) (Y a) i.2.1 * O a i =
      fun z => T a ((x, y), z) := by
    funext z
    have unique (b : Y a → F2) : (∀ c : Y a, z c = b c) ↔ b = fun c : Y a => z c := by simp [funext_iff, eq_comm]
    have same : updateFinset z (Y a) (fun c => z c) = z := by funext c; simp [updateFinset]
    trans ∑ j, O a ((x, y), fun c => z c, j) z
    · simp only [agree, Finset.sum_apply, Pi.mul_apply, coe_mem, true_imp_iff, unique]
      rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type, sum_comm]
      simp [Fintype.sum_prod_type, ite_and]
    simp only [O, same]
    rcases F2.eq_zero_or_one (T a ((x, y), z)) with value | value
    · simp [value]
    have lt : onesBefore (fun y => ix a y) (G a) (fun v => T a ((x, y), v)) z < N a :=
      (card_lt_card ⟨fun _ mem => mem_filter.2 ⟨mem_univ _, (mem_filter.1 mem).2.1⟩, fun sub =>
        (mem_filter.1 (sub (mem_filter.2 ⟨mem_univ z, fun _ _ => rfl, value⟩))).2.2.false⟩).trans_le (sparse a (x, y) z)
    rw [sum_eq_single_of_mem ⟨_, lt⟩ (mem_univ _) fun j _ ne => ite_eq_right fun h => ne (Fin.ext h.2.symm),
      ite_eq_left ⟨value, rfl⟩, value]
  clear_value O
  -- Each term is cut along its own set W of columns.
  let W (a i) := {c ∈ G a | C a i (col a c) = ⟨0, by omega⟩}
  have hW : PTime e W := by unfold W; ptime
  let p (a) (x : A a) (i : (A a × A a) × (Y a → F2) × Fin (N a)) :=
    agree (i.1.1 = x) (S a ()) i.2.1 * sumAlong (W a i) (O a i)
  let q (a) (y : A a) (i : (A a × A a) × (Y a → F2) × Fin (N a)) :=
    agree (i.1.2 = y) (Y a \ S a ()) i.2.1 * sumAlong (G a \ W a i) (O a i)
  refine ⟨fun a _ x => ∑ i, p a x i, fun a _ y => ∑ i, q a y i,
    by unfold p agree sumAlong inside; ptime, by unfold q agree sumAlong inside; ptime,
    fun a _ x => sum_mem fun i _ =>
      Bl.mul (agree_mem_Bl _ _ fun _ mem _ => (mem_sdiff.1 mem).2) (Bl.mono (sumAlong_mem (blind a i)) sdiff_subset),
    fun a _ y => sum_mem fun i _ =>
      Bl.mul (agree_mem_Bl _ _ fun _ mem _ => notMem_sdiff_of_mem_right (mem_inter.1 mem).2)
        (Bl.mono (sumAlong_mem (blind a i)) inter_subset_left),
    fun a x y => ?_⟩
  -- Matching factors multiply to the terms. Two factors of different terms are both blind to t columns.
  have diagonal (i : (A a × A a) × (Y a → F2) × Fin (N a)) :
      agree (i.1.1 = x ∧ i.1.2 = y) (Y a) i.2.1 * O a i = p a x i * q a y i := by
    rw [mul_mul_mul_comm, agree_mul_agree, sumAlong_mul_sumAlong (filter_subset ..) (single a i)]
  rw [Fintype.sum_unique, ← sum, sum_congr rfl fun i _ => diagonal i, add_comm]
  refine sum_mul_sum_add_diag_mem fun i i' ne => ?_
  obtain ⟨U, size, values⟩ := parts a i i' ne ⟨0, by omega⟩ ⟨1, two⟩
  have outside (c : Prop) [Decidable c] (W) (b : Y a → F2) : agree c W b ∈ Bl (columns (G a) (col a) U) :=
    agree_mem_Bl _ _ fun _ mem mem' => absurd (mem_filter.1 mem).1 (disjoint_left.1 (low a) mem')
  refine mem_thin () size (Bl.mul (Bl.mul (outside _ _ _) (Bl.mono (free_sum_inside _ _) fun c mem => ?_))
    (Bl.mul (outside _ _ _) (Bl.mono (free_sum_inside _ _) fun c mem => ?_)))
  all_goals
    obtain ⟨level, column⟩ := mem_filter.1 mem
    simp only [W, mem_sdiff, mem_filter]
    simp [level, values _ column]

end NoAdvice
