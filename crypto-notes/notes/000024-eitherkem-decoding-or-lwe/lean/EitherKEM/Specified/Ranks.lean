import EitherKEM.Specified.Search
/-!
# Sorting the symbols of a block, and the blocks

We can afford to sort by comparing every item with every other. The rank of an item is the number of smaller ones.
-/
noncomputable section
namespace EitherKEM.Specified
open Complexity Circuits Finset
open ShannonKEM (bitAt toNumber)
open ShannonKEM.ReedSolomon (Symbol symbolRank kthMetric reliability)
variable {α ι : Type} [Wired α] [Fintype ι] {b h n t θ : ℕ}

/-! ## Ranks -/

def rankBy (key : ι → ℕ) (i : ι) : ℕ := #{j | key j < key i}

theorem rankBy_lt_rankBy {key : ι → ℕ} {i j : ι} : rankBy key i < rankBy key j ↔ key i < key j := by
  have fewer {i j : ι} (le : key i ≤ key j) : univ.filter (key · < key i) ⊆ univ.filter (key · < key j) :=
    fun a smaller => mem_filter.2 ⟨mem_univ a, (mem_filter.1 smaller).2.trans_le le⟩
  exact ⟨fun lt => not_le.1 fun le => not_le.2 lt (card_le_card (fewer le)), fun lt =>
    card_lt_card ⟨fewer lt.le, fun all => lt_irrefl _ (mem_filter.1 (all (mem_filter.2 ⟨mem_univ i, lt⟩))).2⟩⟩

/-- If the keys are distinct, every rank occurs once. -/
theorem exists_ranking {key : ι → ℕ} (distinct : key.Injective) (size : Fintype.card ι = n) :
    ∃ e : ι ≃ Fin n, ∀ i, (e i : ℕ) = rankBy key i := by
  let rank (i : ι) : Fin n := ⟨rankBy key i, size ▸ card_lt_card (filter_ssubset.2 ⟨i, mem_univ i, lt_irrefl _⟩)⟩
  refine ⟨.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j same => distinct ?_, by simpa⟩),
    fun _ => rfl⟩
  have same : rankBy key i = rankBy key j := congrArg Fin.val same
  exact le_antisymm (not_lt.1 (mt rankBy_lt_rankBy.2 same.not_gt)) (not_lt.1 (mt rankBy_lt_rankBy.2 same.not_lt))

theorem hasNumber_rankBy {key : α → ι → ℕ} (keys : ∀ i, HasNumber b (key · i) t) (c : ℕ)
    (few : Fintype.card ι ≤ 2 ^ c) (i : ι) :
    HasNumber (1 + c) (fun x => rankBy (key x) i) (2 ^ c * (4 * b + (t + t) + 5 * c + 6)) :=
  (HasNumber.count (fun j => decides_lt (keys j) (keys i)) c few).weaken le_rfl (Nat.mul_le_mul_right _ few)
    fun _ => rfl

/-! ## The symbols of a block -/

theorem val_eq_num (a : Symbol h) : ShannonKEM.ReedSolomon.val a = num a := by
  simp [ShannonKEM.ReedSolomon.val, toNumber, sum_range, bitAt, num]

/-- **The 128 best symbols of a block**, in order. -/
theorem finds_best_symbols (size : 7 ≤ h ∧ h ≤ 16) {s : α → Symbol h → ℕ} {pad : α → Symbol h}
    (metrics : ∀ a, HasNumber 10 (s · a) 0) (hpad : IsProj pad) :
    Finds (fun x (best : Fin (2 ^ 7) → Symbol h) => ∀ r a, symbolRank (s x) (pad x) a = r.val ↔ a = best r)
      (2 ^ 40) := by
  let key (x : α) (a : Symbol h) := num (a + pad x) + 2 ^ 16 * s x a
  have tie (a : Symbol h) : HasNumber 16 (fun x => num (a + pad x)) 16 :=
    (HasNumber.of_digits (((IsProj.const a).hasCirc (s := 0)).add (hpad.hasCirc (s := 0)))).weaken size.2
      (by simpa using size.2) fun _ => rfl
  have rank_eq (x : α) (a : Symbol h) : symbolRank (s x) (pad x) a = rankBy (key x) a := by
    refine congrArg card (filter_congr fun b _ => ?_)
    have order {u v s t : ℕ} (_ : u < 2 ^ 16) (_ : v < 2 ^ 16) :
      s < t ∨ s = t ∧ u < v ↔ u + 2 ^ 16 * s < v + 2 ^ 16 * t := by omega
    rw [val_eq_num, val_eq_num]
    exact order ((tie b).lt x) ((tie a).lt x)
  have distinct (x : α) : (key x).Injective := fun a b same => by
    have low {u v s t : ℕ} (_ : u < 2 ^ 16) (_ : v < 2 ^ 16) (_ : u + 2 ^ 16 * s = v + 2 ^ 16 * t) : u = v := by omega
    exact add_right_cancel (num_injective (low ((tie a).lt x) ((tie b).lt x) same))
  have few := card_strings_le size.2
  refine (Finds.storeNumbers (t := 2 ^ 7 * (2 ^ 16 * 81)) (hasNumber_rankBy (key := key)
    (fun a => (tie a).concat (metrics a)) 16 few) few fun X _ e _ ranks => ?_).mono (by decide)
  refine ⟨fun x r => ∑ a, if rankBy (key (e x)) a = r then a else 0, hasCirc_table (fun r => ?_) (by simp),
    fun x r a => ?_⟩
  · exact (HasCirc.sum univ fun a _ => ((ranks a).eq_const r).ite ((IsProj.const a).hasCirc (s := 0))
      ((IsProj.const 0).hasCirc (s := 0))).mono (Nat.mul_le_mul few (by simp; omega))
  obtain ⟨rank, same⟩ := exists_ranking (distinct (e x)) (n := 2 ^ h) (by simp)
  have only (a : Symbol h) :
      rankBy (key (e x)) a = r ↔ a = rank.symm (r.castLE (Nat.pow_le_pow_right two_pos size.1)) := by
    rw [Equiv.eq_symm_apply, Fin.ext_iff, same]
    rfl
  simp only [rank_eq, only, sum_ite_eq', mem_univ, ite_true]

/-! ## The blocks -/

/-- The `k`th least metric, cut off at θ, counts the thresholds that fewer than `k` symbols meet. -/
theorem min_kthMetric (s : Symbol h → ℕ) {k : ℕ} (enough : k < 2 ^ h) :
    min (kthMetric s (k + 1)) θ = #{y : Fin θ | #{a | s a ≤ y} ≤ k} := by
  have reached : k < #{a | s a ≤ kthMetric s (k + 1)} := Nat.sInf_mem (s := {y | k < #{a | s a ≤ y}})
    ⟨univ.sup s, by simpa [filter_true_of_mem fun a h => le_sup (f := s) h] using enough⟩
  have below (y : ℕ) : #{a | s a ≤ y} ≤ k ↔ y < kthMetric s (k + 1) :=
    ⟨fun few => not_le.1 fun le => reached.not_ge (le_trans (by gcongr) few),
      fun lt => not_lt.1 (Nat.notMem_of_lt_sInf (s := {y | k < #{a | s a ≤ y}}) lt)⟩
  simp only [below, Fin.card_filter_val_lt, min_comm]

/-- **The order of the blocks.** Of two that are equally reliable, the earlier goes first. -/
theorem exists_order (size : 7 ≤ h ∧ h ≤ 16) (few : n ≤ 2 ^ 5) (small : θ ≤ 2 ^ 9) {s : α → Fin n → Symbol h → ℕ}
    (metrics : ∀ i a, HasNumber 10 (s · i a) 0) :
    ∃ place : α → Equiv.Perm (Fin n), (∀ i, HasNumber 6 (fun x => place x i) (2 ^ 39)) ∧
      ∀ x i j, place x i < place x j → reliability θ (s x j) ≤ reliability θ (s x i) := by
  let key (x : α) (i : Fin n) := i + 2 ^ 5 * (θ - reliability θ (s x i))
  have within (i : Fin n) (y : ℕ) : HasNumber 17 (fun x => #{a | s x i a ≤ y}) (2 ^ 16 * 126) :=
    (HasNumber.count (fun a => (metrics i a).le_const y) 16 (card_strings_le size.2)).weaken le_rfl
      (Nat.mul_le_mul_right _ (card_strings_le size.2)) fun _ => rfl
  have kth (i : Fin n) (k : ℕ) (enough : k < 2 ^ 7) :=
    (HasNumber.count (fun y : Fin θ => (within i y).le_const k) 9 (by simpa using small)).weaken le_rfl
      (Nat.mul_le_mul_right _ ((Fintype.card_fin θ).trans_le small))
      fun x => min_kthMetric (s x i) (enough.trans_le (Nat.pow_le_pow_right two_pos size.1))
  have keys (i : Fin n) := hasNumber_map₂ (b := 15) (kth i 1 (by decide)) (kth i 0 (by decide))
    (fun u v => i + 2 ^ 5 * (θ - (u - v))) (by omega)
  choose place ranks using fun x => exists_ranking (key := key x)
    (fun i j same => by simp only [key] at same; omega) (Fintype.card_fin n)
  refine ⟨place, fun i => (hasNumber_rankBy (key := key) keys 5 (by simpa using few) i).weaken le_rfl (by decide)
    fun x => ranks x i, fun x i j before => ?_⟩
  rw [Fin.lt_def, ranks, ranks, rankBy_lt_rankBy] at before
  simp only [key, reliability] at before ⊢
  omega

end EitherKEM.Specified
