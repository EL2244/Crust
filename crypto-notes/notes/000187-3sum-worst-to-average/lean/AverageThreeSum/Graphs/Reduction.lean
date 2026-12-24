import AverageThreeSum.Graphs.Count
import AverageThreeSum.Graphs.Edges
import AverageThreeSum.Graphs.Listing
import AverageThreeSum.Method.Residues
import AverageThreeSum.Method.Subtract

/-!
# The reduction for graphs (Section 3 and Proposition 7.5)

The groups have `n` vertices, so that a piece has the solver's size. The solver's weights take `P` values, which is
about how many cliques a block can hold before accidents of the hash make it unusable. So the intervals have length
about `P`, and `n` has to be so small that products of this width are thin. The count is then as many times faster than
`N ^ k` as there are copies, and the solver's work is proportional to their number.

The paper takes Proposition 7.5 from the companion note 000076. The Lean proof of that note has only square products, so here
the proposition is derived from `ListsZeros.clears`, like its counterpart for sums.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter
open MerklePuzzles.Hypergraph (clique)

variable [Scale] [Model] {good : Set ℕ} {k h : ℕ} [two : Fact (2 ≤ k)] {A S T U : ℕ → Type} {a c g i t u ι K L : ℝ}
  [∀ N, Stored (A N)] [∀ N, Numbered (A N)] [Index A] [∀ N, Stored (S N)] [∀ N, Numbered (S N)] [Index S]
  [∀ N, Stored (T N)] [∀ N, Numbered (T N)] [Index T] [∀ N, Stored (U N)] [∀ N, Numbered (U N)] [Index U]

/-! ## Dividing the graph -/

/-- The number of parts of length `r` that it takes to cover `m` things. -/
theorem About.exists_cover {m r : ℕ → ℕ} {x y : ℝ} [Param m] [Param r] [∀ N, NeZero (r N)] (part : About r y)
    (whole : Grows m x) (le : y ≤ x) : ∃ f, Param f ∧ (∀ N, NeZero (f N)) ∧ Grows f (x - y) ∧ ∀ N, m N ≤ f N * r N :=
  have := part.grows_div whole le
  ⟨fun N => m N / r N + 1, inferInstance, inferInstance, .infer,
    fun _ => (Nat.lt_mul_div_succ _ (NeZero.pos _)).le.trans (Nat.mul_comm ..).le⟩

/-- The pieces can be arranged in blocks, if there are enough intervals. -/
theorem exists_blocking [∀ N, Nonempty (A N)] [Count A g] (parts : k = 3 * h)
    (enough : ∀ N, count (A N) ^ h ≤ count (S N) * count (U N)) :
    ∃ groups : ∀ N, (Fin h → A N) × (Fin h → A N) × S N → U N → Fin k → A N,
      (∀ N, IsBlocking (groups N)) ∧ Local groups := by
  obtain ⟨place, pick, -, _, inverse⟩ :=
    exists_local_retraction (T := fun N => Fin h → A N) (U := fun N => S N × U N) enough
  exact ⟨fun N => byThirds parts fun I z => pick N (I, z),
    fun N => isBlocking_byThirds parts fun g => ⟨_, _, inverse N g⟩, by unfold byThirds; locality⟩

/-- Each part may be filled up with twins of its vertices. -/
theorem computes_of_twins {V : ℕ → Type} [∀ N, AddCommGroup (V N)] [∀ N, Stored (V N)] [Sized V 0]
    (zero : ∀ (X : ℕ → Type) [∀ N, Stored (X N)], Local fun N (_ : X N) => (0 : V N)) (enough : ∀ N, N ≤ count (A N))
    (reading : 2 ≤ a) (h : Computes (atLarge good) a fun N (w : Weighted k (A N) (V N)) => InZeroClique w) :
    Computes (atLarge good) a fun N (w : Weighted k (Fin N) (V N)) => InZeroClique w := by
  have := Grows.length
  have filled : Local fun N (w : Weighted k (Fin N) (V N)) (t : Pair k) (u v : A N) =>
      if pos : 0 < N then w t ⟨number u % N, Nat.mod_lt _ pos⟩ ⟨number v % N, Nat.mod_lt _ pos⟩ else 0 := by
    locality
  have answers := (h.comp (filled.fast .infer h.input).computes).step fun N _ yes (e : Fin N × Fin N) =>
    yes (number.symm ⟨e.1, e.1.2.trans_le (enough N)⟩, number.symm ⟨e.2, e.2.2.trans_le (enough N)⟩)
  refine answers.of_eq fun N w => funext fun e => propext ?_
  simp only [dite_eq_left e.1.pos]
  exact inZeroClique_twins (fun u : A N => ⟨number u % N, Nat.mod_lt _ e.1.pos⟩)
    (fun u : Fin N => number.symm ⟨u, u.2.trans_le (enough N)⟩) (fun u => by simp [Nat.mod_eq_of_lt]) w e

/-! ## Counting and subtracting -/

variable {n q D κ : ℕ → ℕ} [Param n] [∀ N, NeZero (n N)] [∀ N, Fact (q N).Prime] [Param q] [Small q] [Param D] [Small D]
  [Param κ] [Small κ]

/-- In a graph that is divided into the groups `A`, an edge lies in a clique of weight zero exactly if one of its blocks
is never cleared. The three costs are those of reading the graph, of the matrix products, and of the solver. -/
theorem ListsZeros.computes_grouped [Count A g] [∀ N, Nonempty (T N)] [∀ N, Fintype (T N)] [Count T t]
    [∀ N, Fintype (S N)] [Count S i] [∀ N, Nonempty (U N)] [∀ N, Fintype (U N)] [Count U u] [size : Grows n ι]
    [Grows (fun N => q N ^ D N) K] [values : Grows (fun N => q N ^ κ N) c]
    (lists : ListsZeros good (fun N => clique k (n N)) (fun N => Fin (D N + κ N) → ZMod (q N)) L) (thin : Thin t u)
    {groups : ∀ N, T N × T N × S N → U N → Fin k → A N} (blocking : ∀ N, IsBlocking (groups N)) (known : Local groups)
    (rare : ∀ N, 16 * count (U N) ≤ q N ^ (D N + κ N)) (d : ℕ → ℕ) [Param d] [Small d]
    (reading : 2 * (g + ι) ≤ a) (counting : k * ι + i + c + 2 * t < a) (listing : 2 * t + i + u + K + L ≤ a) :
    Computes (atLarge good) a fun N (w : Weighted k (A N × ZMod (n N)) (Fin (d N) → ZMod (q N))) => InZeroClique w := by
  have := values.nonneg
  have := size.nonneg
  have := Count.nonneg A
  have : Sized (fun N => Fin k → ZMod (n N)) 0 := .infer
  have pieces : Local fun N (w : Weighted k (A N × ZMod (n N)) (Fin (d N) → ZMod (q N)))
      (piece : (T N × T N × S N) × U N) (e : Pair k × ZMod (n N) × ZMod (n N)) =>
      w e.1 (groups N piece.1 piece.2 e.1.val.1, e.2.1) (groups N piece.1 piece.2 e.1.val.2, e.2.2) := by
    locality
  have blocks := lists.clears (a := a) (Hypergraph.isLocal_clique k n).place _ pieces
    (thin.fast_candidates blocking known n d reading counting) (.of_forall rare)
  have edges := fast_exists_with_key (a := a)
    (fun N (block : (T N × T N × S N) × (Fin k → ZMod (n N))) =>
      firstEdge (cliqueIn (groups N) block (number.symm ⟨0, count_pos (U N)⟩)))
    (by unfold firstEdge cliqueIn; locality)
  exact (edges.computes.comp blocks.computes).of_eq fun N w =>
    funext fun e => propext ((blocking N).inZeroClique_iff _ w e).symm

/-- **Proposition 7.5.** The groups have `N ^ ι` vertices, the intervals have length `N ^ u`, there are `N ^ K` copies,
and a shortened weight takes `N ^ c` values. -/
theorem ListsZeros.solvesCliques
    (lists : ListsZeros good (fun N => clique k (n N)) (fun N => Fin (D N + κ N) → ZMod (q N)) L)
    (parts : k = 3 * h) (size : About n ι) (small : ι ≤ 1)
    {width : ℕ → ℕ} [Param width] [∀ N, NeZero (width N)] (intervals : About width u) (thin : Thin (h * (1 - ι)) u)
    (copies : Grows (fun N => q N ^ D N) K) (values : Grows (fun N => q N ^ κ N) c)
    (rare : ∀ N, 16 * width N ≤ q N ^ (D N + κ N))
    (reading : 2 ≤ a) (counting : k - u + c < a) (listing : k * (1 - ι) + K + L ≤ a) : SolvesCliques good k q a := by
  intro d _ _
  have := size.grows
  have := intervals.grows
  -- Each part has `m` groups, and the `m ^ h` choices for the last third are cut into `m'` intervals.
  obtain ⟨m, _, _, groups, cover⟩ := size.exists_cover Grows.length small
  have choices := Grows.pow (hf := groups) h
  obtain ⟨m', _, _, _, cover'⟩ := intervals.exists_cover choices (thin.le choices.nonneg)
  obtain ⟨_, blocking, known⟩ :=
    exists_blocking (A := fun N => Fin (m N)) (S := fun N => Fin (m' N)) (U := fun N => Fin (width N)) parts cover'
  replace parts : (k : ℝ) = 3 * h := by exact_mod_cast parts
  rw [parts] at counting listing
  have grouped := lists.computes_grouped (a := a) thin blocking known rare d (by linarith) (by rw [parts]; linarith)
    (by linarith)
  have : Sized (fun N => Fin (d N) → ZMod (q N)) 0 := .infer
  exact computes_of_twins (A := fun N => Fin (m N) × ZMod (n N)) (fun _ _ => by locality) cover reading grouped

/-- **The balance in the proof of Theorem 7.2.** Let the modulus `N ^ u` be less than the width `N ^ w` of a thin
product, and let the solver save the factor `n ^ k p ^ (k + 1) / S ≥ N ^ (2 K)`. With `N ^ K` copies, both the count and
the solver then cost about `N ^ (k - K)`. -/
theorem Searches.solvesCliques {P : ℕ → ℕ} [Param P] [∀ N, NeZero (P N)] {s x w : ℝ}
    (solver : Searches good (fun N => positionOf (clique k (n N))) (fun N => ZMod (P N)) s x)
    (parts : k = 3 * h) (size : About n ι) (small : ι ≤ 1) (reads : 2 * ι ≤ s)
    (modulus : Grows P u) (large : k * ι ≤ u) (narrow : u < w) (thin : Thin (h * (1 - ι)) w)
    (saving : s + (k + 1) * x ≤ k * ι - 2 * K) (saves : 0 < K) (reading : 2 ≤ a) (lt : k - K < a) :
    SolvesCliques good k (cliqueField k) a := by
  obtain ⟨_, chance⟩ := solver.nonneg
  have : 0 ≤ (k + 1) * x := mul_nonneg (by positivity) chance
  obtain ⟨δ, _, _, _⟩ : ∃ δ > 0, δ ≤ K ∧ δ ≤ a - (k - K) :=
    ⟨_, lt_min saves (sub_pos.2 lt), min_le_left .., min_le_right ..⟩
  -- The intervals are a little longer than the modulus, and a hashed weight takes more values than that.
  obtain ⟨u', ν, _, narrower, _, _, intervals⟩ := exists_dimension (cliqueField k) (x := (u + w) / 2) (y := w)
    (by linarith [modulus.nonneg]) (by linarith)
  obtain ⟨K', D, _, _, _, _, copies⟩ := exists_dimension (cliqueField k) (x := K) (y := K + δ) saves.le (by linarith)
  obtain ⟨κ, _, _, values, longer⟩ := copies.exists_quotient intervals.grows (by linarith) 4
  have rare (N : ℕ) : 16 * cliqueField k N ^ ν N ≤ cliqueField k N ^ (D N + κ N) :=
    calc 2 ^ 4 * _ ≤ cliqueField k N ^ 4 * cliqueField k N ^ ν N := by gcongr; exact Nat.Prime.two_le Fact.out
      _ ≤ _ := (pow_add ..).ge.trans (Nat.pow_le_pow_right (NeZero.pos _) (longer N))
  -- So there are more hashed weights than residues, and the solver works for these vectors.
  have more : ∀ᶠ N in atTop, P N ≤ cliqueField k N ^ (D N + κ N) :=
    (intervals.exceeds modulus (by linarith)).mono fun N _ => by have := rare N; omega
  have : Sized (fun N => Fin k → ZMod (n N)) 0 := .infer
  have vectors := solver.of_residues (fun _ _ _ _ => congrArg Prod.fst) (Fintype.card_pos (α := Pair k))
    (fun N => D N + κ N) ((copies.grows.poly.mul values.poly).of_le fun _ => (pow_add ..).le) more
  have := Param.pow intervals.grows.poly
  exact (vectors.listsCliques size.grows reads).solvesCliques parts size small intervals (thin.narrower narrower)
    copies.grows values rare reading (by linarith) (by linarith)

end AverageThreeSum
