import MaxCutOneWay.Reduction.Listing
import MerklePuzzles.Method.Subtract

/-!
# Count, list and compare (Section 5)

All pieces get the same masks. We count the candidates, which are the cliques whose weight is zero modulo the masks, and
have the inverter list those whose weight is not actually zero. Where the list is shorter than the count, there is a
solution.

The input is cut into pieces `w (u, g)`. The comparison is made in each *block*, which is one clique `j` in all the
pieces with the same `u`. The companion paper (note 000076) shows that it is correct (`Complete.decides`). Here we bound its cost when
the number of parts grows.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter Matrix

-- Instance search finds the sizes of long tuples of tables.
set_option synthInstance.maxSize 2048

variable [Scale] [Model] {X B G : ℕ → Type} [∀ N, Stored (X N)] {e x g s δ β L : ℝ} {good : Filter ℕ}
  [∀ N, Stored (B N)] [∀ N, Numbered (B N)] [∀ N, Fintype (B N)] [Index B] [Count B x]
  [∀ N, Stored (G N)] [∀ N, Numbered (G N)] [∀ N, Fintype (G N)] [Index G] [Count G g]
  {k b q r l d₀ : ℕ → ℕ} [∀ N, Fact (2 ≤ k N)] [∀ N, NeZero (b N)] [∀ N, Fact (q N).Prime] [∀ N, NeZero (l N)]
  [Param k] [Small k] [Param b] [Param q] [Small q] [Param r] [Small r] [Param l] [Small l] [Param d₀] [Small d₀]
  [vertices : Grows b δ] [Count (fun N => Clique (k N) (b N)) β]
  (w : ∀ N, X N → B N × G N → Labels (k N) (b N) (Fin (d₀ N) → ZMod (q N))) (hw : Local w)
  -- Given a linear map for each clique `j`, we can count in every block the weights that it maps to zero.
  (counter : Fast e fun N (p : X N × (Clique (k N) (b N) → Matrix (Fin (l N)) (Fin (d₀ N)) (ZMod (q N))))
    (block : B N × Clique (k N) (b N)) =>
    candidates (p.2 block.2) fun g => (cliques (k N) (b N)).sum (w N p.1 (block.1, g)) block.2)
  (input : Sized X e) (tables : 2 * δ ≤ L) (listing : x + g + L ≤ e) (blocks : x + β ≤ e)
include hw counter input tables listing blocks

/-- One choice of the masks costs a count and a listing of every piece. -/
theorem samples_iteration {length : ℕ → ℕ} [Param length] [Grows length L]
    {list : ∀ N, Labels (k N) (b N) (Fin (r N + l N) → ZMod (q N)) ×
      Labels (k N) (b N) (Masks (ZMod (q N)) (r N) (l N)) → Law (Fin (length N) → Clique (k N) (b N))}
    (cost : Samples L list) : Samples e fun N input => (cliques (k N) (b N)).iteration (list N) (w N input) := by
  have := Count.nonneg B
  have := Count.nonneg G
  have := cost.nonneg
  have : Count (fun N => Fin ((k N).choose 2) × Fin (b N) × Fin (b N)) L := Count.infer
  have : Index fun N => Clique (k N) (b N) := inferInstance
  have : Sized (fun N => Clique (k N) (b N)) 0 := .infer
  -- Draw the masks and a hash that shortens the weights, and list the false positives of every piece.
  have pieces : Fast e fun N
      (p : X N × Choices (Fin ((k N).choose 2)) (Fin (b N) × Fin (b N)) (ZMod (q N)) (r N) (l N) (d₀ N)) g =>
      (fun e => Matrix.of p.2.1 *ᵥ w N p.1 g e, p.2.2) := Fast.of_local
  have calls := Samples.each pieces cost
  have := calls.output
  have listed : Samples e fun N input => listPieces (list N) (w N input) :=
    Samples.draw (calls.step fun _ p lists => (p.2, lists))
  -- Count the candidates, check the lists, and compare.
  have drawn := Local.id.fast (input.prod listed.output) (input.prod listed.output)
  have counts := counter.comp (drawn.step fun N _ (x, c, _) => (x, fun j => (cliques (k N) (b N)).fingerprintAt c j))
  have records := (drawn.step fun _ _ (_, _, lists) => lists).record (fun N (x, c, _) g j =>
    (cliques (k N) (b N)).fingerprintAt c j *ᵥ (cliques (k N) (b N)).sum (w N x g) j = 0 ∧
      (cliques (k N) (b N)).sum (w N x g) j ≠ 0) (by locality) listing blocks
  refine listed.map (((records.pair counts).step
    fun N _ p (block : B N × Clique (k N) (b N)) => decide (p.1 block = p.2 block)).of_eq ?_)
  rintro N ⟨x, c, lists⟩
  funext ⟨u, j⟩
  simp only [Hypergraph.cleared, recorded]
  congr!

/-- **If we can afford to count the candidates and to list the false positives of every piece, then we can tell which
blocks contain a weight that is itself zero.** -/
theorem HasListing.decideBlocks (lists : HasListing k b q r l good L)
    (long : ∀ N, 16 * count (G N) ≤ q N ^ (r N + l N)) :
    Computes good e fun N input (block : B N × Clique (k N) (b N)) =>
      decide (∃ g, (cliques (k N) (b N)).sum (w N input (block.1, g)) block.2 = 0) := by
  obtain ⟨length, ε, list, _, _, cost, rare, complete⟩ := lists (fun N => 16 * count (G N)) (.infer _)
  -- Repeat the comparison with new masks.
  have copies : Fast e fun N (input : X N) (_ : Fin (repetitions N)) => input := Fast.of_local
  have repeated : Samples e fun N input => (cliques (k N) (b N)).decideBlocks (list N) (w N input) (repetitions N) :=
    (Samples.each copies (samples_iteration w hw counter input tables listing blocks cost)).step
      fun N _ cleared (block : B N × Clique (k N) (b N)) => decide (∀ i, cleared i block = false)
  refine ⟨_, _, repeated, (Negligible.pow_repetitions (p := 7 / 8) (by norm_num) (by norm_num)).mul
    (Index.param (J := fun N => B N × Clique (k N) (b N))).poly, complete.mono fun N complete input => ?_⟩
  rw [← card_eq_count]
  refine complete.decides (w N input) ?_ _
  -- A whole block rarely has a weight that is hashed to zero, or a false positive that is missed.
  have field : (0 : ℝ) < (q N : ℝ) ^ (r N + l N) := pow_pos (Nat.cast_pos.2 (NeZero.pos _)) _
  have hashed : 16 * (count (G N) * (1 / (q N : ℝ) ^ (r N + l N))) ≤ 1 := by
    rw [← mul_assoc, mul_one_div, div_le_one field]
    exact_mod_cast long N
  have missed : 16 * (count (G N) * ε N) ≤ 1 := by simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using rare N
  rw [ZMod.card, card_eq_count, mul_add]
  linarith only [hashed, missed]

end MaxCutOneWay
