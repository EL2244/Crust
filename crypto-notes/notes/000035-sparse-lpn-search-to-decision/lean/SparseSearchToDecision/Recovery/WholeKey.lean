import Shared.Probability.Part
import SparseSearchToDecision.Recovery.Outside

/-!
# The whole key

Lemma 8.4 reads the key outside one region of `3 n` positions. If the key has at least `6 n` bits, then two disjoint
regions give all of it. If positions may repeat, then one can instead turn samples for a key `x` of `n` bits into
samples for `(x, x, x, x)`, and read the last copy with the first three as the region.
-/

noncomputable section
namespace SparseSearchToDecision.Recovery
open Complexity Cryptography Finset Function

variable {n N k M s J T : ℕ} {model : Positions} {P : Predicate k}

/-- For a random key that is likely to be nearly balanced on the region, the list fails with probability `1 / (2 n)`. -/
theorem ListsOutside.on_average [NeZero n] [NeZero N] {U : Fin (3 * n) ↪ Fin N} (h : ListsOutside model P U M s J T)
    (n_le : n ≤ T) {keys : Law (Str N)} (balanced : (keys.pr fun x => ¬NearlyBalanced T (x ∘ U)) ≤ 1 / (4 * T)) :
    ∃ A : (Fin M → Sample N k) → Law (Fin J → Str N), RandomCirc A s ∧ (keys.ex fun x =>
      (((model.sample P x).iid (Fin M)).bind A).pr fun list => ¬∃ j, ∀ v ∉ Set.range U, list j v = x v) ≤
        1 / (2 * n) := by
  obtain ⟨A, circuit, works⟩ := h
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  refine ⟨A, circuit, ?_⟩
  calc _ ≤ 1 / (4 * n) + keys.pr fun x => ¬NearlyBalanced T (x ∘ U) :=
        keys.ex_le_add_pr (by positivity) (fun _ => Law.pr_le_one _ _) fun x good => works x (not_not.1 good)
    _ ≤ 1 / (4 * n) + 1 / (4 * n) := add_le_add le_rfl (balanced.trans (by gcongr))
    _ = 1 / (2 * n) := by ring

/-! ## Two regions -/

theorem pr_unbalanced_region_le [NeZero n] (two : 2 ≤ T) (U : Fin (3 * n) ↪ Fin N) :
    ((unif (Str N)).pr fun x => ¬NearlyBalanced T (x ∘ U)) ≤ 1 / (4 * T) := by
  have uniform : (law fun x : Str N => x ∘ U) = unif (Str (3 * n)) := law_restrict U.injective
  rw [pr_unif_comp uniform (¬NearlyBalanced T ·)]
  refine le_trans (Law.pr_mono _ fun x far => ?_) (pr_imbalanced_le two)
  have nonneg : 0 ≤ n * Real.log T := mul_nonneg n.cast_nonneg (Real.log_nonneg (Nat.one_le_cast.2 (by omega)))
  push_cast
  linarith [not_le.1 far]

theorem exists_disjoint_regions (long : 6 * n ≤ N) :
    ∃ U : Bool → Fin (3 * n) ↪ Fin N, ∀ v ∈ Set.range (U false), v ∉ Set.range (U true) := by
  obtain ⟨both⟩ : Nonempty (Bool × Fin (3 * n) ↪ Fin N) :=
    Embedding.nonempty_of_card_le (by simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega)
  refine ⟨fun b => ⟨fun v => both (b, v), fun _ _ same => congrArg Prod.snd (both.injective same)⟩, ?_⟩
  rintro _ ⟨v, rfl⟩ ⟨v', same⟩
  cases both.injective same

/-- Read the key outside each of two disjoint regions, and combine the two readings in all ways. -/
theorem listsKey_of_two_regions [NeZero n] [NeZero N] (long : 6 * n ≤ N) (two : 2 ≤ T) (n_le : n ≤ T)
    (h : ∀ U : Fin (3 * n) ↪ Fin N, ListsOutside model P U M s J T) :
    ListsKey model P N M (2 * s) (J * J) (1 - 1 / n) := by
  classical
  obtain ⟨U, disjoint⟩ := exists_disjoint_regions long
  choose A circuit fails using fun b => (h (U b)).on_average n_le (pr_unbalanced_region_le two (U b))
  let combine (lists : Bool → Fin J → Str N) (j : Fin (J * J)) (v : Fin N) :=
    if v ∈ Set.range (U false) then lists true (finProdFinEquiv.symm j).2 v
    else lists false (finProdFinEquiv.symm j).1 v
  let misses (b : Bool) (x : Str N) (list : Fin J → Str N) := ¬∃ j, ∀ v ∉ Set.range (U b), list j v = x v
  have one_misses (x : Str N) (lists : Bool → Fin J → Str N) (missing : ¬∃ j, combine lists j = x) :
      misses false x (lists false) ∨ misses true x (lists true) := by
    refine not_and_or.1 fun ⟨⟨j, first⟩, ⟨j', second⟩⟩ => missing ⟨finProdFinEquiv (j, j'), funext fun v => ?_⟩
    simp only [combine, Equiv.symm_apply_apply]
    split_ifs with inside
    exacts [second v (disjoint v inside), first v inside]
  have both : RandomCirc (fun W => (Law.pi fun b => A b W).map combine) (2 * s) :=
    ((RandomCirc.pi circuit).map (IsProj.hasCirc (s := 0) (by fun_prop))).mono (by simp)
  refine .of_random both ?_
  calc _ ≤ (unif (Str N)).ex fun x => ((model.sample P x).iid (Fin M)).ex fun W =>
          (A false W).pr (misses false x) + (A true W).pr (misses true x) := by
        refine Law.ex_mono _ fun x => ((model.sample P x).iid (Fin M)).ex_mono fun W => ?_
        rw [← Law.pr_pi_apply (fun b => A b W) false, ← Law.pr_pi_apply (fun b => A b W) true]
        exact (Law.pi fun b => A b W).pr_le_add (one_misses x)
    _ ≤ 1 / (2 * n) + 1 / (2 * n) := by
        simp only [Law.ex_add]
        exact add_le_add (fails false) (fails true)
    _ = 1 / n := by ring

/-! ## Four copies -/

/-- The key `x`, written `j` times. -/
def copies (j : ℕ) (x : Str n) : Str (j * n) := fun w => x (finProdFinEquiv.symm w).2

theorem copies_apply {j : ℕ} (x : Str n) (c : Fin j) (v : Fin n) : copies j x (finProdFinEquiv (c, v)) = x v := by
  rw [copies, Equiv.symm_apply_apply]

theorem imbalance_copies (j : ℕ) (x : Str n) : imbalance (copies j x) = j * imbalance x := by
  rw [imbalance, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [copies_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, imbalance]

/-- The region that consists of the first three of four copies. -/
def firstThree (n : ℕ) : Fin (3 * n) ↪ Fin (4 * n) where
  toFun := finProdFinEquiv ∘ Prod.map Fin.castSucc id ∘ finProdFinEquiv.symm
  inj' := (Equiv.injective _).comp (((Fin.castSucc_injective 3).prodMap injective_id).comp (Equiv.injective _))

theorem last_copy_outside (v : Fin n) : finProdFinEquiv (Fin.last 3, v) ∉ Set.range (firstThree n) :=
  fun ⟨_, same⟩ => (Fin.castSucc_lt_last _).ne (congrArg Prod.fst (finProdFinEquiv.injective same))

theorem pr_unbalanced_copies_le [NeZero n] (two : 2 ≤ T) :
    ((law (copies 4)).pr fun x => ¬NearlyBalanced T (x ∘ firstThree n)) ≤ 1 / (4 * T) := by
  rw [pr_law]
  refine le_trans (Law.pr_mono _ fun x far => ?_) (pr_imbalanced_le two)
  have three : copies 4 x ∘ firstThree n = copies 3 x := funext fun w => copies_apply x _ _
  rw [three, NearlyBalanced, imbalance_copies, Nat.cast_ofNat] at far
  linarith [not_le.1 far]

/-- Moves each entry `e` of the tuple to the copy `c e` of its position. -/
def spread (c : Fin k → Fin 4) (z : Sample n k) : Sample (4 * n) k := (fun e => finProdFinEquiv (c e, z.1 e), z.2)

/-- When positions may repeat, spreading a sample for `x` at random gives a sample for `(x, x, x, x)`. -/
theorem sample_copies [NeZero n] (P : Predicate k) (x : Str n) :
    Positions.repetitions.sample P (copies 4 x) =
      (Positions.repetitions.sample P x).bind fun z => law fun c => spread c z := by
  have tuples : unif (Tuple (4 * n) k) =
      (unif (Fin k → Fin 4)).bind fun c => (unif (Tuple n k)).map fun a e => finProdFinEquiv (c e, a e) := by
    simp only [unif_fun]
    rw [← law_bijective (finProdFinEquiv (m := 4) (n := n)).bijective, law, ← unif_prod_unif]
    simp only [Law.iid, Law.pi_map, Law.pi_prod]
    rfl
  refine Law.ext' fun φ => ?_
  simp only [Positions.sample, Positions.tuple_repetitions, tuples, Law.ex_bind, Law.ex_map, ex_law, comp_def,
    copies_apply]
  exact (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun a => Law.ex_comm _ _ _)

/-- Spread the samples over four copies of the key, and read the last copy. -/
theorem listsKey_of_copies [NeZero n] (n_le : 4 * n ≤ T) (M_le : M ≤ T)
    (h : ListsOutside .repetitions P (firstThree n) M s J T) :
    ListsKey .repetitions P n M (s + T ^ (2 * k + 11)) J (1 - 1 / n) := by
  have n_pos := NeZero.pos n
  have two : 2 ≤ T := by omega
  obtain ⟨A, circuit, fails⟩ := h.on_average (by omega) (pr_unbalanced_copies_le two)
  let spreadAll (W : Fin M → Sample n k) := Law.pi fun i => law fun c => spread c (W i)
  let lastCopy (list : Fin J → Str (4 * n)) (j : Fin J) (v : Fin n) := list j (finProdFinEquiv (Fin.last 3, v))
  have spreads : RandomCirc spreadAll (T ^ (2 * k + 11)) := by
    have each (i : Fin M) : RandomCirc (fun W : Fin M → Sample n k => law fun c => spread c (W i)) (T ^ (2 * k + 10)) :=
      .coins (unif _) fun c => .pure
        ((hasCirc_of_sample (spread c) two (by omega) (len_sample_le two n_le)).comp_proj (by fun_prop))
    refine (RandomCirc.pi each).mono ?_
    rw [Fintype.card_fin]
    pow_bound
  have whole : RandomCirc (fun W => ((spreadAll W).bind A).map lastCopy) (s + T ^ (2 * k + 11)) :=
    ((spreads.bind circuit).map (IsProj.hasCirc (s := 0) (by fun_prop))).mono (by omega)
  have samples (x : Str n) : (Positions.repetitions.sample P (copies 4 x)).iid (Fin M) =
      ((Positions.repetitions.sample P x).iid (Fin M)).bind spreadAll := by
    rw [sample_copies]
    exact Law.pi_bind _ _
  refine .of_random whole (le_trans ?_ (fails.trans ?_))
  · simp only [ex_law, samples, Law.pr_bind, Law.ex_bind, Law.pr_map]
    refine Law.ex_mono _ fun x => Law.ex_mono _ fun _ => Law.ex_mono _ fun W => Law.pr_mono _ fun list => mt ?_
    exact fun ⟨j, right⟩ => ⟨j, funext fun v => (right _ (last_copy_outside v)).trans (copies_apply x _ v)⟩
  · exact one_div_le_one_div_of_le (Nat.cast_pos.2 n_pos) (le_mul_of_one_le_left n.cast_nonneg one_le_two)

end SparseSearchToDecision.Recovery
