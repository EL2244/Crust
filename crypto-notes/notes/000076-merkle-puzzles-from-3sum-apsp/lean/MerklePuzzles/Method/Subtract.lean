import MerklePuzzles.Method.Lists
import MerklePuzzles.Method.Comparison

/-!
# Count, list and subtract

This is the third link of the proof, and `Lists.decide` is the method in one theorem. To learn which blocks contain a
solution, it is enough to count their candidates and to run the listing function on every piece. These are the two terms
of the cost (3.2). Only the count depends on the problem.
-/

noncomputable section
namespace MerklePuzzles
open Filter Matrix

-- Instance search finds the sizes of long tuples of tables.
set_option synthInstance.maxSize 2000

variable [Scale]

/-- With `λ` coordinates or more, a sum is hashed to zero only with negligible probability. -/
theorem negligible_hash (q κ : ℕ → ℕ) [∀ N, Fact (q N).Prime] :
    Negligible fun N => 1 / (q N : ℝ) ^ (repetitions N + κ N) :=
  (Negligible.pow_repetitions (p := 1 / 2) (by norm_num) (by norm_num)).of_le fun N => by
    have two : (2 : ℝ) ≤ q N := by exact_mod_cast (Fact.out : (q N).Prime).two_le
    rw [_root_.one_div_pow]
    exact one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_left₀ zero_le_two two _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right ..)))

variable [Model] {X B G J P : ℕ → Type} [∀ N, Stored (X N)] {a b g j s L : ℝ}
  [∀ N, Stored (B N)] [∀ N, Numbered (B N)] [∀ N, Fintype (B N)] [Index B] [Count B b]
  [∀ N, Stored (G N)] [∀ N, Numbered (G N)] [∀ N, Fintype (G N)] [Index G] [Count G g]
  [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J] [Count J j]

open Classical in
/-- Given a list for each piece, count in each block the listed pairs that pass a test. This is one tally, whose cost is
the total length of the lists plus the number of blocks. -/
theorem Fast.record {length : ℕ → ℕ} [Param length] [Grows length L]
    {list : ∀ N, X N → B N × G N → Fin (length N) → J N} (hl : Fast a list) (test : ∀ N, X N → B N × G N → J N → Prop)
    (ht : Local test) (le : b + g + L ≤ a) (blocks : b + j ≤ a) :
    Fast a fun N x (k : B N × J N) =>
      ∑ g, if (∃ i, list N x (k.1, g) i = k.2) ∧ test N x (k.1, g) k.2 then 1 else 0 := by
  have := hl.input
  -- A list may repeat itself, so we look up where each entry first occurs.
  have itself : Fast L fun N (l : Fin (length N) → Fin (count (J N))) => l := Fast.of_local
  have firsts := (hl.step fun N _ l (piece : B N × G N) (i : Fin (length N)) => number (l piece i)).each
    (Fast.first itself itself)
  -- A first occurrence that passes the test adds one to its block.
  have keys := hl.step fun N _ l (r : (B N × G N) × Fin (length N)) => number (r.1.1, l r.1 r.2)
  have values := (hl.pair firsts).step fun N x l (r : (B N × G N) × Fin (length N)) =>
    if l.2 r.1 r.2 = some r.2 ∧ test N x r.1 (l.1 r.1 r.2) then 1 else 0
  have queries : Fast a fun N (_ : X N) (k : B N × J N) => number k := Fast.of_local (.table Local.id.snd.toNumber)
  refine (keys.tally values queries).of_eq fun N x => funext fun ⟨b, j⟩ => ?_
  simp only [number.injective.eq_iff]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single b fun b' ne => by simp [ne]]
  refine Finset.sum_congr rfl fun g _ => ?_
  cases found : first fun i => list N x (b, g) i = j with
  | none => simp [first_eq_none.1 found]
  | some i =>
    have listed := (first_eq_some.1 found).1
    rw [Fintype.sum_eq_single i fun k ne => by by_cases h : list N x (b, g) k = j <;> simp [h, found, ne.symm]]
    simp [listed, found, show ∃ i, list N x (b, g) i = j from ⟨i, listed⟩]

variable {C : Type} [∀ N, AddCommGroup (J N)] [∀ N, AddCommGroup (P N)] [∀ N, Stored (P N)] [∀ N, Numbered (P N)]
  [∀ N, Finite (P N)] [Index P] [Stored C] [Numbered C] [Fintype C] [Index fun _ => C]
  {H : ∀ N, Hypergraph (J N) C (P N)} {q κ d₀ : ℕ → ℕ} [∀ N, Fact (q N).Prime] [Param q] [Small q] [Param κ] [Small κ]
  [Param d₀] [Small d₀] {good : Filter ℕ}

@[locality] protected theorem Local.fingerprint {D : ℕ → ℕ} [Param D] [Small D] [∀ N, NeZero (κ N)]
    {Λ : ∀ N, X N → Matrix (Fin (D N + κ N)) (Fin (d₀ N)) (ZMod (q N))} {R : ∀ N, X N → Masks (ZMod (q N)) (D N) (κ N)}
    (hΛ : Local Λ) (hR : Local R) : Local fun N x => fingerprint (Λ N x) (R N x) := by locality

/-- One iteration costs a count and a listing of every piece. -/
theorem samples_iteration (isLocal : Hypergraph.IsLocal H) {D length : ℕ → ℕ} [Param D] [Small D] [∀ N, NeZero (κ N)]
    [Param length] [Grows length L] [Count P L] [input : Sized X s]
    {list : ∀ N, Table C (P N) (Fin (D N + κ N) → ZMod (q N)) × Table C (P N) (Masks (ZMod (q N)) (D N) (κ N)) →
      Law (Fin (length N) → J N)} (cost : Samples L list)
    {w : ∀ N, X N → B N × G N → Table C (P N) (Fin (d₀ N) → ZMod (q N))} (hw : Local w)
    (counter : Fast a fun N (p : X N × (J N → Matrix (Fin (κ N)) (Fin (d₀ N)) (ZMod (q N)))) (k : B N × J N) =>
      candidates (p.2 k.2) fun g => (H N).sum (w N p.1 (k.1, g)) k.2)
    (le : b + g + L ≤ a) (reading : s ≤ a) (blocks : b + j ≤ a) :
    Samples a fun N x => (H N).iteration (list N) (w N x) := by
  have := Count.nonneg B
  have := Count.nonneg G
  have := cost.nonneg
  have := isLocal.place
  -- Draw the hash and the masks, and list the false positives of every piece.
  have pieces : Fast a fun N (p : X N × Choices C (P N) (ZMod (q N)) (D N) (κ N) (d₀ N)) g =>
    (fun e => Matrix.of p.2.1 *ᵥ w N p.1 g e, p.2.2) := Fast.of_local
  have calls := Samples.each pieces cost
  have := calls.output
  have listed : Samples a fun N x => listPieces (list N) (w N x) :=
    Samples.draw (calls.step fun _ p lists => (p.2, lists))
  -- Count the candidates, check the lists, and compare.
  have sized := (input.mono reading).prod listed.output
  have drawn := Local.id.fast sized sized
  have counts := counter.comp (drawn.step fun N _ (x, c, _) => (x, fun j => (H N).fingerprintAt c j))
  have records := (drawn.step fun _ _ (_, _, lists) => lists).record
    (fun N (x, c, _) g j => (H N).fingerprintAt c j *ᵥ (H N).sum (w N x g) j = 0 ∧ (H N).sum (w N x g) j ≠ 0)
    (by locality) le blocks
  refine listed.map (((records.pair counts).step fun N _ p (k : B N × J N) => decide (p.1 k = p.2 k)).of_eq ?_)
  rintro N ⟨x, c, lists⟩
  funext ⟨b, j⟩
  simp only [Hypergraph.cleared, recorded]
  congr!

/-- **Count, list and subtract.** The input `x` is cut into the pieces `w x (b, g)`. Suppose that, given a fingerprint
for each hyperedge, we can count in every block the sums whose fingerprint is zero. If we can also afford to list the
false positives of every piece, then we can tell which blocks contain a sum that is itself zero. -/
theorem Lists.decide [∀ N, Fintype (J N)] [Nonempty C] (lists : Lists H q κ good L)
    (w : ∀ N, X N → B N × G N → Table C (P N) (Fin (d₀ N) → ZMod (q N))) (hw : Local w)
    (counter : Fast a fun N (p : X N × (J N → Matrix (Fin (κ N)) (Fin (d₀ N)) (ZMod (q N)))) (k : B N × J N) =>
      ∑ g, if p.2 k.2 *ᵥ (H N).sum (w N p.1 (k.1, g)) k.2 = 0 then 1 else (0 : ℕ))
    [Sized X s] (le : b + g + L ≤ a) (blocks : max s (b + j) ≤ a := by exponents) :
    Computes good a fun N x (k : B N × J N) => Decidable.decide (∃ g, (H N).sum (w N x (k.1, g)) k.2 = 0) := by
  obtain ⟨large, isLocal, _, _, length, ε, list, _, _, cost, negligible, complete⟩ := lists
  obtain ⟨reading, blocks⟩ := max_le_iff.1 blocks
  -- Make `λ` iterations.
  have copies : Fast a fun N (x : X N) (_ : Fin (repetitions N)) => x := Fast.of_local
  have repeated : Samples a fun N x => (H N).decideBlocks (list N) (w N x) (repetitions N) :=
    (Samples.each copies (samples_iteration isLocal cost hw counter le reading blocks)).step
      fun N _ cleared (k : B N × J N) => Decidable.decide (∀ i, cleared i k = false)
  refine ⟨_, _, repeated, (Negligible.pow_repetitions (p := 7 / 8) (by norm_num) (by norm_num)).mul
    (Index.param (J := fun N => B N × J N)).poly, ?_⟩
  -- At large lengths, a whole block rarely has a sum that is hashed to zero or a false positive that is missed.
  have rare := ((negligible_hash q κ).add negligible).mul (Index.param (J := G)).poly
  filter_upwards [complete, large (rare.eventually_le (p := 1 / 8) (by norm_num))] with N complete rare x
  rw [← card_eq_count]
  exact complete.decides (w N x) (by rwa [ZMod.card, card_eq_count]) _

end MerklePuzzles
