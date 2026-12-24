import AverageThreeSum.Models
import AverageThreeSum.Sums.Triples
import MerklePuzzles.Sums.Counting
import MerklePuzzles.Sums.Hashing
import MerklePuzzles.Sums.Parameters
import MerklePuzzles.Vectors.FromIntegers
import MerklePuzzles.Method.FunctionCost

/-!
# From lists to tables (Lemma 6.2)

These are the standard steps on the worst-case side. One list is split into three by a random colouring. Integers become
vectors of digits, once for each pattern of carries. Each vector is stored at the place given by a random linear hash of
it. Where the paper leaves a place empty, we repeat a vector of the list, which cannot create a solution.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles MerklePuzzles.Sums Filter Matrix
set_option synthInstance.maxSize 2000

/-- Some triple of the table is a zero. -/
def HasZero {G V : Type} [AddCommGroup G] [AddCommGroup V] (W : Table (Fin 3) G V) : Prop :=
  ∃ j, (triples G).sum W j = 0

variable [Scale] [Model] {q : ℕ → ℕ} [∀ N, Fact (q N).Prime] {good : Set ℕ} {a τ : ℝ}

attribute [local instance] Grows.length

variable (q) in
/-- Conv3SUM is solved at the cost `N ^ (a + o(1))`, for tables whose arrays have room for `N` vectors. -/
def SolvesTables (good : Set ℕ) (a : ℝ) : Prop :=
  ∃ ν, Param ν ∧ Small ν ∧ Grows (fun N => q N ^ ν N) a ∧ (∀ N, N * 6 ≤ q N ^ ν N) ∧ ∀ (d : ℕ → ℕ) [Param d] [Small d],
    Computes (atLarge good) a fun N (W : Table (Fin 3) (Vec (q N) (ν N)) (Vec (q N) (d N))) => HasZero W

/-- Without a solver, test all the triples. -/
theorem solvesTables_quadratic [Param q] [Small q] : SolvesTables q good 2 := by
  obtain ⟨ν, param, small, grows, room⟩ := exists_pow_ge (a := 1) q fun N => N * 6
  refine ⟨ν, param, small, grows.mono, room, fun d _ _ => ?_⟩
  exact ((fast_exists (a := 2) fun N => Vec (q N) (ν N) × Vec (q N) (ν N)).call
    fun N (W : Table (Fin 3) (Vec (q N) (ν N)) (Vec (q N) (d N))) j => (triples _).sum W j = 0).computes

/-- **Lemma 6.2(a):** three lists of vectors. A solution survives the hashing with probability 1/2. -/
theorem SolvesTables.vectors [Param q] [Small q] (h : SolvesTables q good a) (linear : 1 ≤ a) (d : ℕ → ℕ) [Param d]
    [Small d] : Computes (atLarge good) a fun N (v : Fin 3 → Fin N → Vec (q N) (d N)) => HasZeroSum v := by
  obtain ⟨ν, _, _, _, room, solves⟩ := h
  have places := Fast.first (a := a) (m := fun N => N)
    (key := fun N (p : (Fin N → Vec (q N) (d N)) × (Fin (ν N) → Vec (q N) (d N))) i => Matrix.of p.2 *ᵥ p.1 i)
    (query := fun N _ (z : Vec (q N) (ν N)) => z) Fast.of_local Fast.of_local
  have arrays := (places.times fun _ => 3).call
    fun N (p : (Fin 3 → Fin N → Vec (q N) (d N)) × (Fin (ν N) → Vec (q N) (d N))) t => (p.1 t, p.2)
  have table := arrays.step fun N p places (e : Fin 3 × Vec (q N) (ν N)) =>
    (places e.1 e.2).elim (if h : 0 < N then p.1 e.1 ⟨0, h⟩ else 0) (p.1 e.1)
  refine computes_of_test (test := fun N p => HasZero (arrange (Matrix.of p.2 *ᵥ ·) p.1))
    ((solves d).comp table.computes) (p := 1 / 2) (by norm_num) (by norm_num) ?sound (.of_forall fun N v yes => ?likely)
  case sound => exact (eventually_gt_atTop 0).mono fun N pos v _ ⟨_, zero⟩ => hasZeroSum_of_arrange pos zero
  case likely =>
    have room : (N * 6 : ℝ) ≤ Fintype.card (Vec (q N) (ν N)) := by rw [card_eq_count]; exact_mod_cast room N
    have loses := pr_arrange_loses (fun Λ : Fin (ν N) → Vec (q N) (d N) => .mk' (Matrix.of Λ *ᵥ ·) (mulVec_add _))
      (one_div_nonneg.2 (Nat.cast_nonneg _)) (fun _ nonzero => (pr_eq_of_unif (law_mulVec nonzero) 0).le) yes
    refine le_trans (Law.pr_mono _ fun _ => not_exists.1) (loses.trans ?_)
    rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    linarith

/-- **Lemma 6.2(b):** three lists of integers. -/
theorem SolvesTables.integers (h : SolvesTables (fieldSize 3) good a) (linear : 1 ≤ a) (W : ℕ → ℕ) [Param W] :
    Computes (atLarge good) a fun N (v : Fin 3 → Fin N → Bounded (W N)) => HasZeroSum fun t i => (v t i : ℤ) := by
  obtain ⟨m, d, code, _, _, _, _, _, spec⟩ := exists_vector_codes 3 (by decide) W
  have digits : Fast a fun N (v : Fin 3 → Fin N → Bounded (W N)) carries t i => code N (carries, v t i) := Fast.of_local
  refine ((Computes.each digits (h.vectors linear d)).step fun _ _ yes => ∃ carries, yes carries).of_eq fun N v => ?_
  have three (i j k : Fin N) : (v 0 i + v 1 j + v 2 k : ℤ) = 0 ↔
      ∃ carries, code N (carries, v 0 i) + code N (carries, v 1 j) + code N (carries, v 2 k) = 0 := by
    have := spec N (fun t : Fin 3 => (v t (![i, j, k] t) : ℤ)) (Fintype.card_fin 3) fun t => (v t _).2
    simp only [Fin.sum_univ_three] at this
    exact this
  simp only [HasZeroSum, three]
  exact propext ⟨fun ⟨carries, i, j, k, h⟩ => ⟨i, j, k, carries, h⟩, fun ⟨i, j, k, carries, h⟩ => ⟨carries, i, j, k, h⟩⟩

/-- **One list.** The entries of the colour `t` make up the list `t`, which is padded by repeating the first of them. -/
theorem computes_oneList {Y Γ : ℕ → Type} [∀ N, Stored (Y N)] [∀ N, AddCommGroup (Γ N)] {s : ℝ} [entry : Sized Y s]
    (value : ∀ N, Y N → Γ N)
    (h : Computes (atLarge good) a fun N (v : Fin 3 → Fin N → Y N) => HasZeroSum fun t i => value N (v t i))
    (le : 1 + s ≤ a := by exponents) :
    Computes (atLarge good) a fun N (v : Fin N → Y N) => ∃ I, tripleSum (Γ N) N (fun u => value N (v u)) I = 0 := by
  have := entry.nonneg
  have firsts := Fast.first (a := a) (m := fun N => N) (key := fun N (p : (Fin N → Y N) × (Fin N → Fin 3)) => p.2)
    (query := fun _ _ (t : Fin 3) => t) Fast.of_local Fast.of_local
  have lists : Fast a fun N (p : ((Fin N → Y N) × (Fin N → Fin 3)) × (Fin 3 → Option (Fin N))) t (i : Fin N) =>
    p.1.1 (if p.1.2 i = t then i else (p.2 t).getD i) := Fast.of_local
  -- The test passes if the three lists have a solution and every colour is used.
  have test := firsts.computes.bind ((h.comp lists.computes).step fun _ p yes => yes ∧ ∀ t, (p.2 t).isSome = true)
  refine computes_of_test test (p := 26 / 27) (by norm_num) (by norm_num)
    (.of_forall fun N v colour ⟨⟨i, j, k, zero⟩, used⟩ => ?sound) (.of_forall fun N v ⟨I, zero⟩ => ?likely)
  case sound =>
    have coloured (t : Fin 3) (i : Fin N) :
        colour (if colour i = t then i else (first fun u => colour u = t).getD i) = t := by
      obtain ⟨u, found : (first fun u => colour u = t) = some u⟩ := Option.isSome_iff_exists.1 (used t)
      rw [found]
      split_ifs with same
      exacts [same, (first_eq_some.1 found).1]
    have distinct (t t' : Fin 3) (i i' : Fin N) (ne : t ≠ t') :=
      ne_of_apply_ne colour (((coloured t i).trans_ne ne).trans_eq (coloured t' i').symm)
    obtain ⟨I, same⟩ := exists_triple (fun u => value N (v u))
      ⟨distinct 0 1 i j (by decide), distinct 0 2 i k (by decide), distinct 1 2 j k (by decide)⟩
    exact ⟨I, same.trans zero⟩
  case likely =>
    have rainbow : ((unif (Fin N → Fin 3)).pr fun colour => ¬ (fun t => colour (I.val t)) = id) = 26 / 27 := by
      rw [Law.pr_not, pr_eq_of_unif (law_restrict I.injective)]
      norm_num
    refine (Law.pr_mono _ fun colour => mt fun separates => ?_).trans_eq rainbow
    replace separates (t : Fin 3) : colour (I.val t) = t := congrFun separates t
    exact ⟨⟨I.val 0, I.val 1, I.val 2, by simpa only [tripleSum_eq, separates, ite_true] using zero⟩,
      fun t => Option.isSome_iff_ne_none.2 fun none => first_eq_none.1 none _ (separates t)⟩

theorem SolvesTables.threeSum (h : SolvesTables (fieldSize 3) good a) (cost : Cost) [Implements cost] (linear : 1 ≤ a)
    (lt : a < τ) : ∀ Q ∈ [threeSum, threeListSum], ∀ c, Reliably good cost (Q c) τ := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun c => cost.decides (computes_oneList (fun _ => Subtype.val) (h.integers linear fun N => N ^ c)) lt,
    fun c => cost.decides (h.integers linear fun N => N ^ c) lt⟩

theorem SolvesTables.threeXor (h : SolvesTables (fun _ => 2) good a) (cost : Cost) [Implements cost] (linear : 1 ≤ a)
    (lt : a < τ) : ∀ Q ∈ [threeXor, threeListXor], ∀ c, Reliably good cost (Q c) τ := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun c => cost.decides (computes_oneList (fun _ v => v) (h.vectors linear fun N => c * Nat.clog 2 N)) lt,
    fun c => cost.decides (h.vectors linear fun N => c * Nat.clog 2 N) lt⟩

omit [Scale] [Model]

/-- The textbook bound. -/
theorem threeSum_quadratic (cost : Cost) (lt : 2 < τ) :
    ∀ Q ∈ [threeSum, threeListSum], ∀ c, Reliably .univ cost (Q c) τ :=
  let ⟨_, _, _⟩ := cost.exists_model
  solvesTables_quadratic.threeSum cost one_le_two lt

theorem threeXor_quadratic (cost : Cost) (lt : 2 < τ) :
    ∀ Q ∈ [threeXor, threeListXor], ∀ c, Reliably .univ cost (Q c) τ :=
  let ⟨_, _, _⟩ := cost.exists_model
  solvesTables_quadratic.threeXor cost one_le_two lt

end AverageThreeSum
