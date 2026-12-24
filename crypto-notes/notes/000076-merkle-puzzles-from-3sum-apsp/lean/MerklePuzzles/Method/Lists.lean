import MerklePuzzles.Method.Listing
import MerklePuzzles.Method.FunctionCost
import MerklePuzzles.Merkle.Invertible
import MerklePuzzles.Cost.Computes

/-!
# The cost of listing (Lemma 10.6)

This is the second of the three links of the proof. An inverter that succeeds with probability `n ^ (-x)` is called
`n ^ ((K + 1) x + o(1))` times, where `K` is the number of positions of a hyperedge, and then it misses a false positive
only with negligible probability. Preparing a call costs no more than writing down its table.

We always use `D = λ` masks, which is more than the paper takes. Then a sum is hashed to zero only with negligible
probability, and the blocks of the comparison need no bound on their size.
-/

noncomputable section
namespace MerklePuzzles
open Filter

-- Instance search finds the sizes of long tuples of tables.
set_option synthInstance.maxSize 2000

variable [Scale] [Model] {J P : ℕ → Type} {C : Type} [∀ N, AddCommGroup (J N)] [∀ N, Stored (J N)]
  [∀ N, AddCommGroup (P N)] [∀ N, Stored (P N)] [∀ N, Numbered (P N)] [∀ N, Finite (P N)]
  [Stored C] [Numbered C] [Fintype C]

/-- At the lengths in `good`, the false positives of any table on `H` can be listed at the cost `n ^ (L + o(1))`. The
field has `q` elements, and fingerprints have `κ` coordinates. This is all that the reductions use of the
eavesdropper. -/
structure Lists (H : ∀ N, Hypergraph (J N) C (P N)) (q κ : ℕ → ℕ) [∀ N, Fact (q N).Prime] (good : Filter ℕ) (L : ℝ) :
    Prop where
  large : good ≤ atTop
  isLocal : Hypergraph.IsLocal H
  places : Count P L
  coordinates : ∀ N, NeZero (κ N)
  listing : ∃ (length : ℕ → ℕ) (ε : ℕ → ℝ)
    (list : ∀ N, Table C (P N) (Fin (repetitions N + κ N) → ZMod (q N)) ×
      Table C (P N) (Masks (ZMod (q N)) (repetitions N) (κ N)) → Law (Fin (length N) → J N)),
    Param length ∧ Grows length L ∧ Samples L list ∧ Negligible ε ∧ ∀ᶠ N in good, (H N).Complete (list N) (ε N)

theorem Lists.mono {H : ∀ N, Hypergraph (J N) C (P N)} {q κ : ℕ → ℕ} [∀ N, Fact (q N).Prime] {good : Filter ℕ}
    {L L' : ℝ} (h : Lists H q κ good L) (le : L ≤ L') : Lists H q κ good L' :=
  have ⟨length, ε, list, param, grows, cost, complete⟩ := h.listing
  { h with
    places := ⟨h.places.grows.mono le⟩
    listing := ⟨length, ε, list, param, grows.mono le, cost.mono le, complete⟩ }

variable [∀ N, Numbered (J N)] [∀ N, Finite (J N)] [Index J] [Index P] [Index fun _ => C] [Inhabited C] [DecidableEq C]
  {H : ∀ N, Hypergraph (J N) C (P N)} {q D κ : ℕ → ℕ} [∀ N, Fact (q N).Prime] [Param q] [Small q] [Param D] [Small D]
  [Param κ] [Small κ] {e x : ℝ} {good : Filter ℕ}

section
variable (isLocal : Hypergraph.IsLocal H) [Count P e]
  {inverter : ∀ N, Table C (P N) (Entry (ZMod (q N)) (D N) (κ N)) × (Fin (κ N) → ZMod (q N)) → Law (J N)}
  (cost : Samples e inverter)
include isLocal cost

/-- The disguise adds nothing to the inverter's cost. -/
theorem samples_findZero : Samples e fun N => (H N).findZero (inverter N) := by
  obtain ⟨_, _, _⟩ := isLocal
  have := cost.nonneg
  have := cost.output
  have _ {X : ℕ → Type} [∀ N, Stored (X N)] : Local fun N (_ : X N) => (default : C) := .const _
  have puzzle : Fast e fun N
      (p : Table C (P N) (Entry (ZMod (q N)) (D N) (κ N)) × Disguise (J N) C (ZMod (q N)) (D N) (κ N)) =>
      (H N).disguise p.1 p.2 := Fast.of_local
  exact Samples.draw ((cost.comp puzzle).step fun _ p j => j - p.2.shift)

/-- The listing function makes `m ^ (K + 1)` calls for each of `n ^ o(1)` guesses. -/
theorem samples_listing (m : ℕ → ℕ) [∀ N, NeZero (m N)] [Param m] (grows : Grows m x) :
    Samples (e + (Fintype.card C + 1) * x) fun N => (H N).listing (inverter N) (m N) := by
  have := cost.nonneg
  have : 0 ≤ (Fintype.card C + 1) * x := mul_nonneg (by positivity) grows.nonneg
  have copy : Fast e fun N (p : Table C (P N) (Entry (ZMod (q N)) (D N) (κ N)) × Table C (P N) (ZMod (m N)) ×
      Table C (P N) (Entry (ZMod (q N)) (D N) (κ N))) => keepColour p.2.1 0 p.1 p.2.2 := Fast.of_local
  have attempt : Samples e fun N s => (resample (m N) s).bind ((H N).findZero (inverter N)) :=
    Samples.draw
      (k := fun N s (c : Table C (P N) (ZMod (m N)) × _) => (H N).findZero (inverter N) (keepColour c.1 0 s c.2))
      ((samples_findZero isLocal cost).comp copy)
  have guesses : Fast (e + (Fintype.card C + 1) * x) fun N
      (p : Table C (P N) (Fin (D N + κ N) → ZMod (q N)) × Table C (P N) (Masks (ZMod (q N)) (D N) (κ N)))
      (i : (Fin (D N + 1) × ZMod (q N)) × Fin (m N ^ (Fintype.card C + 1))) e => masked i.1.1 i.1.2 (p.1 e) (p.2 e) :=
    Fast.of_local
  exact Samples.each guesses attempt

end

/-- **An inverter for Φ lists the false positives.** If it succeeds with probability `1 / A`, then each resampled copy
keeps one position in `λ A`. -/
theorem Invertible.lists [coordinates : ∀ N, NeZero (κ N)]
    (h : Invertible (fun N => (H N).Φ (ZMod (q N)) (repetitions N) (κ N)) good e x) (large : good ≤ atTop)
    (isLocal : Hypergraph.IsLocal H) (places : Count P e) : Lists H q κ good (e + (Fintype.card C + 1) * x) := by
  obtain ⟨inverter, cost, A, _, grows, pos, succeeds⟩ := h
  have := cost.nonneg
  have := cost.output
  have : 0 ≤ (Fintype.card C + 1) * x := mul_nonneg (by positivity) grows.nonneg
  have _ (N) : NeZero (repetitions N * A N) := ⟨(Nat.mul_pos (repetitions_pos N) (pos N)).ne'⟩
  -- The list has one entry for each call.
  let length (N : ℕ) :=
    count ((Fin (repetitions N + 1) × ZMod (q N)) × Fin ((repetitions N * A N) ^ (Fintype.card C + 1)))
  have param : Param length := Index.param
  have short : Grows length ((Fintype.card C + 1) * x) := (Count.infer (J := fun N =>
    (Fin (repetitions N + 1) × ZMod (q N)) × Fin ((repetitions N * A N) ^ (Fintype.card C + 1)))).grows
  have numbered := (samples_listing (x := x) isLocal cost (fun N => repetitions N * A N) .infer).step
    (fun N _ l (i : Fin (length N)) => l (number.symm i)) (.table (Local.id.fst.snd.app Local.id.snd.ofNumber))
  -- It misses a false positive with probability `exp (-λ / 8)`.
  refine ⟨large, isLocal, Count.infer, coordinates, length, _, _, param, short.mono, numbered,
    .pow_repetitions (Real.exp_pos (-(1 / 8))) (Real.exp_lt_one_iff.2 (by norm_num)), ?_⟩
  filter_upwards [succeeds] with N succeeds
  refine (((H N).listing_complete (inverter N) (repetitions N * A N)).renumber number.symm).mono ?_
  rw [div_le_iff₀ (Nat.cast_pos.2 (pos N))] at succeeds
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left succeeds (Nat.cast_nonneg (repetitions N))]

end MerklePuzzles
