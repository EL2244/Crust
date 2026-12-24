import CliqueCounting.Tests.Baseline
import CliqueCounting.Tests.Reading
import CliqueCounting.Triangles
import Shared.Complexity.WordRAM.Hierarchy

/-!
# The definitions mean what they should

Cases that meet the definitions and cases that fail them. That a word RAM also pays for computing, and not only for
reading, is the shared library's `Complexity.WordRAM.time_hierarchy`.
-/

namespace CliqueCounting

open Complexity Complexity.WordRAM Filter Finset Shared

/-! ## Time -/

/-- The hypothesis holds for edges. -/
theorem cliqueHypothesis_two : CliqueHypothesis 2 := fun α lt detects => by
  have : ω ≤ 3 := matMulExponent_le_three ℚ
  have := detection_is_quadratic 2 le_rfl α detects
  push_cast at lt
  linarith

/-- If `ω = 2`, it holds for triangles. -/
theorem cliqueHypothesis_three (h : ω = 2) : CliqueHypothesis 3 := fun α lt detects => by
  have := detection_is_quadratic 3 (by norm_num) α detects
  rw [h] at lt
  push_cast at lt
  linarith

/-- It fails for vertices: three instructions read `n`, compare it with zero and print the result. -/
theorem not_cliqueHypothesis_one : ¬CliqueHypothesis 1 := fun hard => by
  refine hard 0 (by have := two_le_ω; push_cast; linarith)
    ⟨⟨[.input 0 1, .op .less 0 1 0, .print 0], 0⟩, fun _ => 3, .const 3 le_rfl, fun n G => ⟨le_rfl, ?_⟩⟩
  have fits : n < 2 ^ Machine.wordLength ⟨[.input 0 1, .op .less 0 1 0, .print 0], 0⟩ (graphInput G) := by
    rw [Machine.wordLength, scale_graphInput, zero_add, one_mul]
    exact ((Nat.le_mul_self n).trans (Nat.le_succ _)).trans_lt Nat.lt_log2_self
  have pos := Machine.wordLength_pos ⟨[.input 0 1, .op .less 0 1 0, .print 0], 0⟩ (graphInput G)
  generalize Machine.wordLength _ _ = w at fits pos
  have free : G.CliqueFree 1 ↔ n = 0 := by
    refine ⟨fun free => by_contra fun ne => free {⟨0, Nat.pos_of_ne_zero ne⟩} (by simp), ?_⟩
    rintro rfl
    exact G.cliqueFree_of_card_lt (by simp)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 pos
  obtain rfl | hn := n.eq_zero_or_pos <;>
    simp [Program.run, Instr.exec, Config.assign, Op.eval, graphInput, free, BitVec.lt_def, Nat.mod_eq_of_lt fits, *]
  omega

/-- The weaker form follows from the hypothesis for infinitely many `k`. -/
theorem weakCliqueHypothesis_of_frequently (hard : ∃ᶠ k in atTop, CliqueHypothesis k) : WeakCliqueHypothesis := fun ⟨c, lt, easy⟩ =>
  let ⟨k, hard, pos, easy⟩ := (hard.and_eventually ((eventually_gt_atTop 0).and easy)).exists
  hard _ (by linarith [mul_lt_mul_of_pos_right lt (Nat.cast_pos.2 pos : (0 : ℝ) < k)]) easy

deriving instance Countable for Op, Instr, Machine

/-- One program serves all sizes: some bit that depends on `n` alone is not found in any time. -/
theorem exists_not_inTime : ∃ bit : ℕ → ℕ, (∀ n, bit n ≤ 1) ∧ ∀ α, ¬InTime (fun n _ => bit n) α := by
  classical
  have : Nonempty Machine := ⟨⟨[], 0⟩⟩
  obtain ⟨M, all⟩ := exists_surjective_nat Machine
  refine ⟨fun n => if ∃ t, (M n).Outputs (graphInput (⊥ : SimpleGraph (Fin n))) [0] t then 1 else 0,
    fun n => by dsimp only; split_ifs <;> simp, fun α ⟨N, T, _, outputs⟩ => ?_⟩
  obtain ⟨n, rfl⟩ := all N
  have out := outputs n ⊥
  dsimp only at out
  split_ifs at out with zero
  · simpa using Program.Outputs.unique out zero.choose_spec
  · exact zero ⟨_, out⟩

/-! ## Arithmetic operations -/

variable {F : Type} [Field F]

/-- The count to beat: one product gives the exponent `K τ` for every `τ > ω_F`. With `K = 1`, the bound in `NoSavingForTriangles`
is the best possible. -/
theorem sumsCliques_by_one_product {τ : ℝ} (h : matMulExponent F < τ) (K : ℕ) : SumsCliques F (3 * K) (K * τ) :=
  have hτ := (two_le_matMulExponent F).trans h.le
  (multipliesMatrices_of_lt h).sumsCliques hτ (mul_nonneg K.cast_nonneg (zero_le_two.trans hτ))
    fun mul => mul.sums_by_one_product hτ le_rfl

/-- An output of a circuit depends on at most `2 s + 1` inputs. -/
theorem exists_inputs_read {ι κ : Type} (C : ArithCircuit F ι κ) (k : κ) : ∃ Q : Finset ι, #Q ≤ 2 * C.size + 1 ∧
    ∀ x x' : ι → F, (∀ i ∈ Q, x i = x' i) → C.eval x k = C.eval x' k := by
  classical
  let Q := (univ.biUnion fun j => (C.left j).getLeft?.toFinset ∪ (C.right j).getLeft?.toFinset) ∪ (C.out k).getLeft?.toFinset
  have one (o : Option ι) : #o.toFinset ≤ 1 := by cases o <;> simp
  refine ⟨Q, (card_union_le ..).trans (Nat.add_le_add ((card_biUnion_le_card_mul _ _ 2 fun j _ =>
    (card_union_le ..).trans (Nat.add_le_add (one _) (one _))).trans_eq (by simp [mul_comm])) (one _)), fun x x' agree => ?_⟩
  have gate (t : ℕ) (lt : t < C.size) : C.value x ⟨t, lt⟩ = C.value x' ⟨t, lt⟩ := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rw [ArithCircuit.value, ArithCircuit.value]
      congr 1
      · rcases h : C.left ⟨t, lt⟩ with i | c | j
        exacts [agree i (mem_union_left _ (mem_biUnion.2 ⟨⟨t, lt⟩, mem_univ _, by simp [h]⟩)), rfl, ih j j.2 _]
      · rcases h : C.right ⟨t, lt⟩ with i | c | j
        exacts [agree i (mem_union_left _ (mem_biUnion.2 ⟨⟨t, lt⟩, mem_univ _, by simp [h]⟩)), rfl, ih j j.2 _]
  unfold ArithCircuit.eval
  rcases h : C.out k with i | c | j
  exacts [agree i (mem_union_right _ (by simp [h])), rfl, gate ..]

/-- Over every field, finite or not, the clique sum needs an exponent of at least two, because it depends on `n²` weights. -/
theorem SumsCliques.two_le {k : ℕ} {α : ℝ} (h : SumsCliques F (k + 2) α) : 2 ≤ α := by
  classical
  obtain ⟨C, small, computes⟩ := h
  refine small.le_exponent 3 ((eventually_ge_atTop 2).mono fun n large => ?_)
  obtain ⟨Q, few, same⟩ := exists_inputs_read (C n) ()
  have read (a b : Fin n) : (((0 : Fin (k + 2)), a), ((1 : Fin (k + 2)), b)) ∈ Q := by
    by_contra unread
    -- The weights of a single clique, with and without its first edge.
    let c (i : Fin (k + 2)) : Fin n := if i = 1 then b else a
    let e (p : VertexPair (k + 2) n) : F := if p.1.2 = c p.1.1 ∧ p.2.2 = c p.2.1 then 1 else 0
    have support (e' : VertexPair (k + 2) n → F) (zero : ∀ p, e p = 0 → e' p = 0) :
        cliqueSum e' = ∏ i, ∏ j > i, e' ((i, c i), (j, c j)) := by
      refine Fintype.sum_eq_single c fun s ne => ?_
      obtain ⟨i, differs⟩ := Function.ne_iff.1 ne
      obtain rfl | pos := (Fin.zero_le i).eq_or_lt
      · exact prod_eq_zero (mem_univ 0) (prod_eq_zero (i := 1) (by simp) (zero _ (ite_eq_right fun h => differs h.1)))
      · exact prod_eq_zero (mem_univ 0) (prod_eq_zero (i := i) (mem_Ioi.2 pos) (zero _ (ite_eq_right fun h => differs h.2)))
    have equal := same e (Function.update e ((0, a), (1, b)) 0) fun p mem =>
      (Function.update_of_ne (ne_of_mem_of_not_mem mem unread) ..).symm
    rw [computes, computes, support e fun _ => id, support _ fun p zero => by rw [Function.update_apply, zero, ite_self],
      prod_eq_zero (f := fun i => ∏ j > i, Function.update e _ 0 _) (mem_univ 0)
        (prod_eq_zero (i := 1) (by simp) (by simp [c]))] at equal
    simp [e] at equal
  have : n * n ≤ #Q := by
    simpa using card_le_card_of_injOn (s := univ) (t := Q) (fun p : Fin n × Fin n => ((0, p.1), (1, p.2)))
      (fun p _ => read ..) fun p _ p' _ eq => by simpa [Prod.ext_iff] using eq
  have : 2 * 2 ≤ n * n := Nat.mul_le_mul large large
  rw [Real.rpow_two, ← Nat.cast_pow, Nat.cast_le, sq]
  omega

/-! ## The black box -/

theorem Computes.map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {S T : Set A} {s : ℕ} {calls : List ℕ}
    (h : Computes S s calls T) : Computes (φ '' S) s calls (φ '' T) := by
  induction h with
  | start => exact .start
  | @op _ _ _ a b o _ ha hb ih =>
    have : φ (o.eval a b) = o.eval (φ a) (φ b) := by cases o <;> simp [ArithOp.eval]
    rw [Set.image_insert_eq, this]
    exact ih.op o ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  | @call _ _ _ N X Y _ hX hY ih =>
    have entries (Z : Matrix (Fin N) (Fin N) A) : φ '' Set.range Z.vec = Set.range (Z.map φ).vec := (Set.range_comp ..).symm
    rw [Set.image_union, entries, Matrix.map_mul]
    exact ih.call (entries X ▸ Set.image_mono hX) (entries Y ▸ Set.image_mono hY)

/-- A program with calls works over every field and with every method of multiplying: put the circuits in place of the calls.
The weights `x` may be the variables of a polynomial ring, or the coordinate functions on the inputs from `F`. -/
theorem ReducesToProducts.exists_circuit {k n s : ℕ} {calls : List ℕ} (h : ReducesToProducts k n s calls)
    {A : Type} [CommRing A] [Algebra F A] (x : VertexPair k n → A)
    (box : ∀ N, ArithCircuit F (Fin N × Fin N ⊕ Fin N × Fin N) (Fin N × Fin N))
    (correct : ∀ N (X Y : Matrix (Fin N) (Fin N) A), (box N).eval (Sum.elim X.vec Y.vec) = (X * Y).vec) :
    ∃ C : ArithCircuit F (VertexPair k n) Unit, C.size ≤ s + (calls.map fun N => (box N).size).sum ∧ C.eval x () = cliqueSum x := by
  obtain ⟨T, program, mem⟩ := h
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom A) x
  have start : φ '' (Set.range MvPolynomial.X ∪ Set.range MvPolynomial.C) ⊆ given F x := by
    rintro _ ⟨_, ⟨p, rfl⟩ | ⟨c, rfl⟩, rfl⟩
    exacts [.inl ⟨p, by simp [φ]⟩, .inr ⟨c, by simp [φ]⟩]
  have run : Reaches (fun N => (box N).size) (given F x) (s + (calls.map fun N => (box N).size).sum)
      (Set.range fun _ : Unit => φ (cliqueSum .X)) :=
    Reaches.of_more ⟨_, _, _, program.map φ, le_rfl, Set.range_subset_iff.2 fun _ => ⟨_, mem, rfl⟩⟩ start
  obtain ⟨C, small, computes⟩ := run.exists_circuit correct
  exact ⟨C, small, by simp [computes, cliqueSum, φ]⟩

/-- The cost in `BlackBox` bounds the operations over every field in which products of order `N` take `O(N ^ τ)` operations. -/
theorem MultipliesMatrices.sumsCliques_of_calls {k : ℕ} {τ α : ℝ} (mul : MultipliesMatrices F τ) {s : ℕ → ℕ} {calls : ℕ → List ℕ}
    (h : ∀ n, ReducesToProducts k n (s n) (calls n))
    (cost : IsBigOPow (fun n => s n + ((calls n).map fun N : ℕ => (N : ℝ) ^ τ).sum) α) : SumsCliques F k α := by
  obtain ⟨box, c, hc, cheap, correct⟩ : ∃ (box : ∀ N, ArithCircuit F (Fin N × Fin N ⊕ Fin N × Fin N) (Fin N × Fin N)) (c : ℝ), 1 ≤ c ∧
      (∀ N, (box N).size ≤ c * (N : ℝ) ^ τ) ∧
      ∀ N (X Y : Matrix (Fin N) (Fin N) F), (box N).eval (Sum.elim X.vec Y.vec) = (X * Y).vec := by
    obtain ⟨box, cheap, correct⟩ := mul
    obtain ⟨c, -, cheap⟩ := cheap.exists_le
    refine ⟨fun | 0 => ⟨0, Fin.elim0, (·.elim0), (·.elim0), (·.1.elim0)⟩ | N + 1 => box (N + 1), max 1 c, le_max_left .., ?_, ?_⟩
    · rintro (_ | N)
      · exact Nat.cast_zero.trans_le (by positivity)
      · exact (cheap _ N.succ_pos).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    · rintro (_ | N) X Y
      exacts [funext (·.1.elim0), correct _ X Y]
  choose C small computes using fun n => (h n).exists_circuit (fun p (e : VertexPair k n → F) => e p) box fun N X Y =>
    funext₂ fun p e => by
      rw [eval_apply, Matrix.vec, Matrix.mul_apply, Finset.sum_apply]
      exact (congrArg ((box N).eval · _) (by ext (_ | _) <;> rfl)).trans (congrFun (correct N (X.map (· e)) (Y.map (· e))) p)
  refine ⟨C, cost.of_le_mul c fun n => (Nat.cast_le.2 (small n)).trans ?_, fun n e => ?_⟩
  · rw [Nat.cast_add, Nat.cast_list_sum, List.map_map, mul_add, ← List.sum_map_mul_left]
    exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) hc) (List.sum_le_sum fun N _ => cheap N)
  · simpa only [eval_apply, cliqueSum, Finset.sum_apply, Finset.prod_apply] using congrFun (computes n) e

/-- For triangles, a program gains nothing on a price `N ^ τ` with `τ ≤ ω`, whatever it builds in. So if `ω > 2`, `BlackBox` fails for
`K = 1`. -/
theorem no_saving_on_calls_for_triangles {τ α : ℝ} (pos : 0 < τ) (hτ : τ ≤ ω) {s : ℕ → ℕ} {calls : ℕ → List ℕ}
    (h : ∀ n, ReducesToProducts 3 n (s n) (calls n))
    (cost : IsBigOPow (fun n => s n + ((calls n).map fun N : ℕ => (N : ℝ) ^ τ).sum) α) : τ ≤ α := by
  have charge {p : ℝ} (hp : 1 ≤ p) (s : ℕ) (calls : List ℕ) :
      s + (calls.map fun N : ℕ => (N : ℝ) ^ (τ * p)).sum ≤ (s + (calls.map fun N : ℕ => (N : ℝ) ^ τ).sum) ^ p := by
    induction calls with
    | nil =>
      obtain rfl | pos := s.eq_zero_or_pos
      · simpa using Real.rpow_nonneg le_rfl p
      · simpa using Real.rpow_le_rpow_of_exponent_le (x := s) (by exact_mod_cast pos) hp
    | cons N calls ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [add_left_comm, add_left_comm (s : ℝ), Real.rpow_mul N.cast_nonneg]
      exact (add_le_add le_rfl ih).trans (Real.add_rpow_le_rpow_add (by positivity)
        (add_nonneg s.cast_nonneg (List.sum_nonneg (List.forall_mem_map.2 fun N _ => by positivity))) hp)
  -- Raise the price to any exponent `τ p` above `ω`, where circuits answer the calls.
  have raised {p : ℝ} (above : ω < τ * p) : ω ≤ α * p := by
    have hp : 1 ≤ p := by nlinarith
    exact no_saving_for_triangles _ ((multipliesMatrices_of_lt above).sumsCliques_of_calls h
      ((cost.rpow (zero_le_one.trans hp)).of_le (fun n => charge hp ..) fun n =>
        add_nonneg (Nat.cast_nonneg _) (List.sum_nonneg (List.forall_mem_map.2 fun N _ => by positivity))))
  refine le_of_not_gt fun lt => ?_
  obtain ⟨β, above, below⟩ := _root_.exists_between (max_lt lt pos)
  obtain ⟨hα, hβ⟩ := max_lt_iff.1 above
  have p : 0 < ω / β := div_pos (pos.trans_le hτ) hβ
  have exact : β * (ω / β) = ω := mul_div_cancel₀ _ hβ.ne'
  linarith [raised (exact.symm.trans_lt (mul_lt_mul_of_pos_right below p)), mul_lt_mul_of_pos_right hα p]

end CliqueCounting
