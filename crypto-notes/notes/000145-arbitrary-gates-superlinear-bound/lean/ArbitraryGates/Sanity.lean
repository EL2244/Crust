import ArbitraryGates.Background.Characters
import ArbitraryGates.Function.Layout
import ArbitraryGates.Function.Networks
import ArbitraryGates.Sanity.MostMaps
import Shared.Probability.Fourier.Cube

/-! # Tests of the definitions

A lower bound is worthless if its model can compute nothing, or if its function is not the one that it seems to be.
Here each model computes every function within the obvious bounds and easy functions within smaller ones, the functions
do sort, and a large ε would make sorting easy. `Sanity/MostMaps.lean` shows that the obvious bound on wires is about
right for most maps. -/

noncomputable section
namespace ArbitraryGates.Sanity
open Complexity Finset ProofSystems Superlinear
variable {n m k s L j W : ℕ}

/-! ## The models can compute what they should -/

/-- No map on `n` bits needs more than n² wires. -/
theorem square_wires_suffice (f : (Fin n → F2) → Fin n → F2) : HasWires f (n * n) := by simpa using hasWires_of_any f

/-- A Boolean function, however hard, takes one gate with `n` wires. -/
theorem one_gate_suffices (f : (Fin n → F2) → F2) : HasWires f n := by simpa using hasWires_of_any f

/-- Arbitrary gates are at least as strong as ordinary ones. -/
theorem ordinary_gates_have_two_wires {f : (Fin n → F2) → Fin m → F2} (h : HasCirc f s) : HasWires f (2 * s) :=
  hasWires_of_hasCirc h

/-- Circuits compose and their wires add up, so wide gates can feed further gates, to any depth. -/
theorem wires_add_up {α β γ : Type} [Bits α] [Bits β] [Bits γ] {f : α → β} {g : β → γ} {t : ℕ}
    (first : HasWires f s) (second : HasWires g t) : HasWires (g ∘ f) (s + t) := by
  obtain ⟨C, few, computes⟩ := first
  obtain ⟨D, few', computes'⟩ := second
  let early : Source (Idx α) C.size → Idx α ⊕ Bool ⊕ Fin C.size ⊕ Fin D.size
    | .input i => .inl i
    | .const b => .inr (.inl b)
    | .gate j => .inr (.inr (.inl j))
  let late : Source (Idx β) D.size → Idx α ⊕ Bool ⊕ Fin C.size ⊕ Fin D.size
    | .input i => early (C.out i)
    | .const b => .inr (.inl b)
    | .gate j => .inr (.inr (.inr j))
  let value (x : Idx α → Bool) : Fin C.size ⊕ Fin D.size → Bool := Sum.elim (C.value x) (D.value (C.eval x))
  have same (x w) : (early w).elim x (Sum.elim id (value x)) = C.wire x w := by cases w <;> rfl
  have same' (x w) : (late w).elim x (Sum.elim id (value x)) = D.wire (C.eval x) w := by
    cases w
    exacts [(same x _).trans (C.eval_eq x _).symm, rfl, rfl]
  have below (w u) (h : early w = .inr (.inr u)) : ∃ i, w = .gate i ∧ u = .inl i := by
    cases w <;> cases h
    exact ⟨_, rfl, rfl⟩
  obtain ⟨E, _, -, -, wires, -, eval⟩ := Circuit.exists_of_graph (Sum.elim C.gate D.gate)
    (Sum.rec (fun j a => early (C.arg j a)) fun j a => late (D.arg j a)) (fun o => late (D.out o))
    (Sum.elim Fin.val fun j => C.size + j)
    (by
      rintro (j | j) a u h
      · obtain ⟨i, source, rfl⟩ := below _ _ h
        exact C.acyclic j a i source
      · rcases source : D.arg j a with i | _ | i <;> simp only [source, late] at h
        · obtain ⟨i, -, rfl⟩ := below _ _ h
          exact i.2.trans_le (Nat.le_add_right _ _)
        · cases h
        · cases h
          exact Nat.add_lt_add_left (D.acyclic j a i source) _)
    value (by
      rintro x (j | j)
      exacts [(C.value_eq x j).trans (congrArg _ (funext fun a => (same x _).symm)),
        (D.value_eq _ j).trans (congrArg _ (funext fun a => (same' x _).symm))])
  refine ⟨E, ?_, fun x => funext fun o => ?_⟩
  · simpa [wires, ← Circuit.wires_eq_sum] using Nat.add_le_add few few'
  · simp only [eval, same', ← D.eval_eq, computes, computes', Function.comp_apply]

/-- If the whole output fits into the common bits, no probe is needed. -/
theorem no_probes_with_the_output (f : (Fin n → F2) → Fin m → F2) : HasProbes f m 0 :=
  ⟨fun x i => f x i = 1, fun y i => .leaf (y i.1), fun _ _ => le_rfl, fun _ _ => rfl⟩

/-- Without common bits, it is enough to probe the whole input. -/
theorem probing_everything_suffices (f : (Fin n → F2) → Fin m → F2) : HasProbes f 0 n := by
  refine hasProbes_iff.2 ⟨fun _ v => truthValues (f (ofTruthValues _ v)), fun _ i => ?_, fun x => ⟨default, by simp⟩⟩
  exact (HasDecisionTree.of_dependsOn univ fun u v same => by rw [funext fun i => same i (mem_univ i)]).mono
    (card_idx.trans (len_word n)).le

/-- Probes are adaptive: two of them choose between two bits, a function that depends on three. -/
theorem probes_are_adaptive : HasProbes (fun x : Fin 3 → F2 => if x 0 = 1 then x 1 else x 2) 0 2 :=
  ⟨default, fun _ _ => .query ⟨0, ()⟩ fun b => .query ⟨if b then 1 else 2, ()⟩ .leaf, fun _ _ => le_rfl,
    fun x _ => by by_cases h : x 0 = 1 <;> simp [DecisionTree.eval, truthValues, bit, h]⟩

/-- Every function is one CNF of width `n`, with a clause for each of its zeros. -/
theorem one_wide_cnf_suffices (f : (Fin n → F2) → F2) : IsOrOfCNFs f n 1 := by
  classical
  let differs (y : Fin n → F2) : Clause (Idx (Fin n → F2)) := List.ofFn fun i => (⟨i, ()⟩, y i ≠ 1)
  have holds (x y) : (differs y).Holds (truthValues x) ↔ x ≠ y := by
    simp only [Clause.Holds, differs, List.mem_ofFn, exists_exists_eq_and, Function.ne_iff]
    exact exists_congr fun i => (by decide : ∀ a b : F2, decide (a = 1) = decide (b ≠ 1) ↔ a ≠ b) (x i) (y i)
  refine ⟨1, le_rfl, fun _ => ({y | f y ≠ 1} : Finset _).toList.map differs,
    fun _ => List.forall_mem_map.2 fun _ _ => List.length_ofFn.le, fun x => ?_⟩
  simp only [CNF.Holds, List.forall_mem_map, holds, mem_toList, mem_filter, mem_univ, true_and, not_imp_not]
  simp

/-- Every function is a disjunction of at most 2ⁿ CNFs of width 1, one for each of its ones. -/
theorem many_narrow_cnfs_suffice (f : (Fin n → F2) → F2) : IsOrOfCNFs f 1 (2 ^ n) := by
  classical
  let equals (y : Fin n → F2) : CNF (Idx (Fin n → F2)) := List.ofFn fun i => [(⟨i, ()⟩, y i = 1)]
  have holds (x y) : (equals y).Holds (truthValues x) ↔ x = y := by
    simp only [CNF.Holds, Clause.Holds, equals, List.forall_mem_ofFn_iff, List.mem_singleton, exists_eq_left,
      funext_iff]
    exact forall_congr' fun i => (by decide : ∀ a b : F2, decide (a = 1) = decide (b = 1) ↔ a = b) (x i) (y i)
  let ones := (Fintype.equivFin {y // f y = 1}).symm
  refine ⟨_, (Fintype.card_subtype_le _).trans (card_word n).le, fun i => equals (ones i),
    fun _ => List.forall_mem_ofFn_iff.2 fun _ => le_rfl, fun x => ?_⟩
  simp only [holds]
  exact ⟨fun one => ⟨ones.symm ⟨x, one⟩, by simp⟩, fun ⟨i, same⟩ => same ▸ (ones i).2⟩

/-- So it is also a threshold function of such CNFs. -/
theorem thresholds_suffice (f : (Fin n → F2) → F2) : IsThresholdOfCNFs f 1 (2 ^ n) :=
  (many_narrow_cnfs_suffice f).threshold

/-- The bound for parity fades as the width grows. On `m * k` bits it is a disjunction of at most 2ᵐ CNFs of width `k`,
one for each odd list of the parities of `m` groups of bits. -/
theorem parity_fades (m k : ℕ) : IsOrOfCNFs (fun x : Fin m → Fin k → F2 => ∑ i, ∑ c, x i c) k (2 ^ m) := by
  classical
  let differs (i : Fin m) (y : Fin k → F2) : Clause (Idx (Fin m → Fin k → F2)) :=
    List.ofFn fun c => (⟨i, c, ()⟩, y c ≠ 1)
  have misses (x i y) : (differs i y).Holds (truthValues x) ↔ x i ≠ y := by
    simp only [Clause.Holds, differs, List.mem_ofFn, exists_exists_eq_and, Function.ne_iff]
    exact exists_congr fun c => (by decide : ∀ a b : F2, decide (a = 1) = decide (b ≠ 1) ↔ a ≠ b) (x i c) (y c)
  let parities (p : Fin m → F2) : CNF (Idx (Fin m → Fin k → F2)) :=
    ({q | ∑ c, q.2 c ≠ p q.1} : Finset (Fin m × (Fin k → F2))).toList.map fun q => differs q.1 q.2
  have holds (x p) : (parities p).Holds (truthValues x) ↔ (fun i => ∑ c, x i c) = p := by
    simp only [CNF.Holds, parities, List.forall_mem_map, misses, mem_toList, mem_filter, mem_univ, true_and,
      not_imp_not, Prod.forall, funext_iff (g := p)]
    exact forall_congr' fun i => by simp
  let odd := (Fintype.equivFin {p : Fin m → F2 // ∑ i, p i = 1}).symm
  refine ⟨_, (Fintype.card_subtype_le _).trans (card_word m).le, fun i => parities (odd i),
    fun _ => List.forall_mem_map.2 fun _ _ => List.length_ofFn.le, fun x => ?_⟩
  simp only [holds]
  exact ⟨fun one => ⟨odd.symm ⟨_, one⟩, by simp⟩, fun ⟨i, same⟩ => (congrArg (∑ i, · i) same).trans (odd i).2⟩

/-- With O(bⱼ²) gates for each bit, a circuit predicts the sorting form perfectly. So the level in Theorem 6.3 cannot
stay the same as `t` grows. -/
theorem large_circuits_predict (base : 2 ≤ L) (j T : ℕ) :
    ∃ guess, HasCirc guess (22 * (addressLength L j + 1) ^ 2 * len (Words L j T)) ∧
      correlation guess (sortingForm L j T) = 1 := by
  classical
  have network := hasCirc_sortBlocks base j T
  have product : HasCirc
      (fun x : Keys L j T × Words L j T × Words L j T => bits (sortBlocks L j T (x.1, x.2.1)) ⬝ᵥ bits x.2.2)
      (20 * ((addressLength L j + 1) * (addressLength L j + 1) * len (Words L j T)) +
        2 * Fintype.card (Idx (Words L j T))) := by gates
  refine ⟨_, product.mono ?_, ?_⟩
  · rw [card_idx, sq]
    have pos := (addressLength L j).succ_pos
    linarith [Nat.le_mul_of_pos_left (len (Words L j T)) (Nat.mul_pos pos pos)]
  have form (x) : bitSign (sortingForm L j T x) = character (sortBlocks L j T (x.1, x.2.1)) x.2.2 := by
    simp only [sortingForm, bitSign_sum, character_pi, character_bit]
  have agree (x : Keys L j T × Words L j T × Words L j T) :
      bitSign (bits (sortBlocks L j T (x.1, x.2.1)) ⬝ᵥ bits x.2.2 + sortingForm L j T x) = 1 := by
    rw [bitSign_add, form]
    exact bitSign_mul_self _
  simp [correlation, agree]

/-! ## The functions sort -/

/-- `sortBlock` permutes the words so that the keys do not decrease and words with equal keys keep their order. -/
theorem sortBlock_is_the_stable_sort {ω : Type} (key : Fin W → Fin k → F2) (word : Fin W → ω) :
    ∃ σ : Equiv.Perm (Fin W), sortBlock key word = word ∘ σ ∧
      ∀ p q, p < q → num (key (σ p)) < num (key (σ q)) ∨ key (σ p) = key (σ q) ∧ σ p < σ q :=
  ⟨Tuple.sort (num ∘ key), rfl, fun _ _ lt => stableKey_lt_iff.1 (strictMono_stableKey key lt)⟩

/-- The block of Figure 3, with the keys 5, 2, 7, 2. -/
theorem figure_three {ω : Type} (X : Fin 4 → ω) : sortBlock (fun i => bin 3 (![5, 2, 7, 2] i)) X = X ∘ ![1, 3, 0, 2] :=
  sortBlock_eq_of_stableKey (σ := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩) (by decide) X

/-- `sortNumbers` permutes the numbers into ascending order. -/
theorem sortNumbers_sorts (x : Fin W → Fin k → F2) :
    (∃ σ : Equiv.Perm (Fin W), sortNumbers W k x = x ∘ σ) ∧ Monotone fun p => num (sortNumbers W k x p) :=
  ⟨⟨Tuple.sort (num ∘ x), rfl⟩, Tuple.monotone_sort (num ∘ x)⟩

/-- If a level is short enough, then with a suitable control string the explicit functions are the sorting map and the
sorting form of that level. Each bit of the input is a constant or a bit of `s`, `X` or `Z`. -/
theorem sortingMap_sorts (power : L.isPowerOfTwo) (base : 2 ≤ L) (level : 1 ≤ j)
    (fits : 4 * addressLength L j ≤ Nat.log 2 (n / 3)) :
    ∃ T ≥ 1, len (Words L j T) = partLength n ∧
      ∃ input : Keys L j T × Words L j T × Words L j T → Fin n → F2, IsProj input ∧ ∀ s X Z,
        readBlocks (sortingMap n (input (s, X, Z))) 0 = sortBlocks L j T (s, X) ∧
        sortingParity n (input (s, X, Z)) = sortingForm L j T (s, X, Z) :=
  exists_layout power base level fits

/-! ## Why ε is small -/

/-- `len` counts bits. -/
theorem len_blocks (T W k : ℕ) : len (Blocks T W k) = T * W * k := by rw [mul_assoc]; lengths

/-- The keys are 3 / (128 L) times as long as the words. -/
theorem keys_are_short (L j T : ℕ) : 128 * L * len (Keys L j T) = 3 * len (Words L j T) := by
  rw [len_blocks, len_blocks, keyLength, wordLength]
  ring

/-- If the common bits can hold the keys, then one probe finds any bit of the sorted words. -/
theorem one_probe_with_the_keys (L j T : ℕ) : HasProbes (sortBlocks L j T) (len (Keys L j T)) 1 := by
  let tree (s : Keys L j T) : Idx (Words L j T) → DecisionTree (Idx (Keys L j T × Words L j T)) Bool
    | ⟨t, p, c⟩ => .query (.inr ⟨t, sortBlock (s t) id p, c⟩) .leaf
  refine ⟨fun x => recode _ x.1, fun y => tree (recode _ y), fun _ ⟨_, _, _⟩ => le_rfl, fun (s, X) ⟨t, p, c⟩ => ?_⟩
  beta_reduce
  rw [recode_recode (by simp)]
  rfl

/-- A circuit without gates can bet that all keys are zero, and then the words are already in order. -/
theorem lucky_without_gates (L j T : ℕ) : HasCirc (fun x : Keys L j T × Words L j T => x.2) 0 ∧
    1 / 2 ^ len (Keys L j T) ≤ (unif _).pr fun x : Keys L j T × Words L j T => x.2 = sortBlocks L j T x := by
  classical
  refine ⟨by gates, le_trans (le_of_eq ?_) (Law.pr_mono _ (E := fun x => x.1 = 0) ?_)⟩
  · rw [pr_unif_fst (· = 0), pr_unif_eq, card_strings, Nat.cast_pow, Nat.cast_ofNat]
  · rintro ⟨_, X⟩ rfl
    exact funext fun t => (sortBlock_eq_of_stableKey (σ := 1) (fun _ _ le => Nat.add_le_add_left le _) (X t)).symm

end ArbitraryGates.Sanity
