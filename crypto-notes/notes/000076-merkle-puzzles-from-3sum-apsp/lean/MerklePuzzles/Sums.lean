import MerklePuzzles.Method.Subtract
import MerklePuzzles.Models.Solvable
import MerklePuzzles.Sums.Counting
import MerklePuzzles.Sums.Hashing
import MerklePuzzles.Sums.Parameters
import MerklePuzzles.Vectors.FromIntegers

/-!
# 3SUM and 3XOR from a listing function (Section 11)

The protocol's arrays have length `r = q ^ ν`, which is about `N ^ σ`. If the false positives of such a table are listed
at the cost `N ^ L`, then the worst case is solved at the cost

    N r³ + (N / r)² N ^ L,

where the first term is for counting and the second for listing. This is equation (3.2).

The method decides whether an arbitrary table has a triple of sum zero. Lists of vectors are hashed into such a table,
and integers are written as vectors of digits.
-/

noncomputable section
namespace MerklePuzzles
open Filter Matrix Sums

variable [Scale] [Model] {q ν κ : ℕ → ℕ} [∀ N, Fact (q N).Prime] [Param q] [Small q] [Param ν] [Small ν]
  {good : Filter ℕ} {σ L a : ℝ}

/-- A place in an array of the input: a segment, and a place within it. -/
abbrev Sums.Place (q ν₀ ν : ℕ) : Type := Vec q ν₀ × Vec q ν

/-- A triple of a piece, given by its first two places. -/
abbrev Sums.Triple (q ν : ℕ) : Type := Vec q ν × Vec q ν

section
variable [length : Grows (fun N => q N ^ ν N) σ]

/-- Hashing three lists into a table takes one batch of lookups for each list. -/
theorem Sums.fast_arrange (ν₀ d : ℕ → ℕ) [Param ν₀] [Small ν₀] [Grows (fun N => q N ^ ν₀ N) (1 - σ)] [Param d]
    [Small d] :
    Fast 1 fun N (p : (Fin 3 → Fin N → Vec (q N) (d N)) × HashKey (ZMod (q N)) (ν₀ N) (ν N) (d N)) =>
      arrange (linearHash p.2) p.1 := by
  have := Grows.length
  have places := Fast.first (a := 1) (m := fun N => N)
    (key := fun N (p : (Fin N → Vec (q N) (d N)) × HashKey (ZMod (q N)) (ν₀ N) (ν N) (d N)) i => linearHash p.2 (p.1 i))
    (query := fun N _ (z : Place (q N) (ν₀ N) (ν N)) => z) Fast.of_local Fast.of_local
  have all := (places.times fun _ => 3).call
    fun N (p : (Fin 3 → Fin N → Vec (q N) (d N)) × HashKey (ZMod (q N)) (ν₀ N) (ν N) (d N)) t => (p.1 t, p.2)
  exact all.step fun N p places (e : Fin 3 × Place (q N) (ν₀ N) (ν N)) =>
    (places e.1 e.2).elim (if h : 0 < N then p.1 e.1 ⟨0, h⟩ else 0) (p.1 e.1)

variable [Param κ] [Small κ] [Grows (fun N => q N ^ κ N) (2 * σ)]

/-- **The count costs `N r³`.** For each of the `r²` triples `j`, one transform of length `(N / r) · r²` counts the
pieces in which the sum at `j` has the fingerprint zero. -/
theorem Sums.fast_candidates (ν₀ d : ℕ → ℕ) [Param ν₀] [Small ν₀] [segments : Grows (fun N => q N ^ ν₀ N) (1 - σ)]
    [Param d] [Small d] :
    Fast (1 + 3 * σ) fun N (p : Table (Fin 3) (Place (q N) (ν₀ N) (ν N)) (Vec (q N) (d N)) ×
        (Triple (q N) (ν N) → Matrix (Fin (κ N)) (Fin (d N)) (ZMod (q N)))) (j : Triple (q N) (ν N)) =>
      ∑ g, if p.2 j *ᵥ (triples _).sum (piece p.1 g) j = 0 then 1 else 0 := by
  have := length.nonneg
  have := segments.nonneg
  -- Follow `j` through all the pieces, and replace each entry that it meets by its fingerprint.
  have fingerprints : Fast (1 + 3 * σ) fun N (p : Table (Fin 3) (Place (q N) (ν₀ N) (ν N)) (Vec (q N) (d N)) ×
      (Triple (q N) (ν N) → Matrix (Fin (κ N)) (Fin (d N)) (ZMod (q N)))) j e => p.2 j *ᵥ across p.1 j e :=
    Fast.of_local
  refine (fingerprints.each (fast_count_zeros q ν₀ κ)).of_eq fun N p => funext fun j => ?_
  simp only [sum_piece]
  simp only [triples_sum, mulVec_add]

variable (lists : Lists (fun N => triples (Vec (q N) (ν N))) q κ good L)
  (counting : 1 + 3 * σ ≤ a) (listing : 2 * (1 - σ) + L ≤ a)
include lists counting listing

/-- **Proposition 11.5.** Is there a triple of sum zero in an arbitrary table? One transform counts the candidates at
one triple of every piece, and one listing covers every triple of one piece. -/
theorem Lists.computes_table (ν₀ d : ℕ → ℕ) [Param ν₀] [Small ν₀] [segments : Grows (fun N => q N ^ ν₀ N) (1 - σ)]
    [Param d] [Small d] :
    Computes good a fun N (W : Table (Fin 3) (Place (q N) (ν₀ N) (ν N)) (Vec (q N) (d N))) =>
      ∃ j, (triples _).sum W j = 0 := by
  have := length.nonneg
  have := segments.nonneg
  have : Sized (fun N => Triple (q N) (ν N)) 0 := .infer
  -- Count, list and subtract. There is one block for each triple `j`, which consists of all the pieces.
  have counter := ((fast_candidates (q := q) (ν := ν) (κ := κ) ν₀ d).mono counting).step
    fun N _ candidates (k : Unit × Triple (q N) (ν N)) => candidates k.2
  have blocks := lists.decide (a := a) (B := fun _ => Unit)
    (fun N (W : Table (Fin 3) (Place (q N) (ν₀ N) (ν N)) (Vec (q N) (d N))) g => piece W g.2)
    (by locality) counter (by exponents)
  -- Answer yes if some block contains a solution.
  have total := (Fast.countTrue (a := a) (fun N => Unit × Triple (q N) (ν N))
    fun N (answers : _ → Bool) k => answers k = true).computes.comp blocks
  refine (total.step fun _ _ total => 0 < total).of_eq fun N W => propext ?_
  rw [← exists_zero_iff_piece, Finset.card_pos]
  exact ⟨fun ⟨k, hk⟩ => ⟨k.2, of_decide_eq_true (Finset.mem_filter.1 hk).2⟩,
    fun ⟨j, hj⟩ => ⟨((), j), Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hj⟩⟩⟩

set_option synthInstance.maxSize 400 in
/-- **Lemma 11.3(a).** The same question for three lists of `N` vectors. They are hashed into `λ` tables, each of which
keeps a solution with probability 1/2. -/
theorem Lists.computes_vectors (le : σ ≤ 1) (long : ∀ᶠ N in atTop, (scale N : ℝ) ^ σ ≤ (q N ^ ν N : ℕ))
    (d : ℕ → ℕ) [Param d] [Small d] : Computes good a fun N (v : Fin 3 → Fin N → Vec (q N) (d N)) => HasZeroSum v := by
  obtain ⟨ν₀, _, _, _, room⟩ := exists_segments (fun N => (Fact.out : (q N).Prime).two_le) le long
  have := length.nonneg
  have := Grows.length
  have tables := (((fast_arrange (q := q) (ν := ν) ν₀ d).mono (b := a)).times repetitions).call
    fun N (p : (Fin 3 → Fin N → Vec (q N) (d N)) × (Fin (repetitions N) → HashKey (ZMod (q N)) (ν₀ N) (ν N) (d N))) r =>
      (p.1, p.2 r)
  have answers := Computes.each tables (lists.computes_table counting listing ν₀ d)
  refine Computes.of_random (answers.step fun _ _ answers => ∃ r, answers r)
    (.pow_repetitions (p := 1 / 2) (by norm_num) (by norm_num)) ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono lists.large] with N pos v
  exact pr_hashes_wrong pos (by simpa using room N) v _

end

variable [Param κ] [Small κ] (counting : 1 + 3 * σ ≤ a) (listing : 2 * (1 - σ) + L ≤ a) (le : σ ≤ 1)
include counting listing le

/-- **3XOR** is the case `q = 2`. -/
protected theorem Lists.threeXor [length : Grows (fun N => 2 ^ ν N) σ] [Grows (fun N => 2 ^ κ N) (2 * σ)]
    (lists : Lists (fun N => triples (Vec 2 (ν N))) (fun _ => 2) κ good L)
    (long : ∀ᶠ N in atTop, (scale N : ℝ) ^ σ ≤ (2 ^ ν N : ℕ)) (c : ℕ) : Solvable good a (threeXor c) := by
  classical
  have := length.nonneg
  have := Grows.length
  have vectors : Fast a fun N (v : Fin 3 → Fin N → BitString (c * Nat.clog 2 N)) t i l => ((v t i l).toNat : ZMod 2) :=
    Fast.of_local
  have answer := (lists.computes_vectors counting listing le long fun N => c * Nat.clog 2 N).comp vectors.computes
  refine Solvable.of_computes (answer.step fun _ _ yes => Decidable.decide yes) (.of_forall fun N v _ => ?_)
  have xor : ∀ x y z : Bool, (x.toNat + y.toNat + z.toNat : ZMod 2) = 0 ↔ (x ^^ y ^^ z) = false := by decide
  refine decide_eq_true_iff.trans ?_
  simp only [HasZeroSum, funext_iff, Pi.add_apply, Pi.zero_apply, xor]

/-- **3SUM** (Lemma 11.3(b)). The integers are written as vectors of digits, once for each pattern of carries. -/
protected theorem Lists.threeSum [length : Grows (fun N => fieldSize 3 N ^ ν N) σ]
    [Grows (fun N => fieldSize 3 N ^ κ N) (2 * σ)]
    (lists : Lists (fun N => triples (Vec (fieldSize 3 N) (ν N))) (fieldSize 3) κ good L)
    (long : ∀ᶠ N in atTop, (scale N : ℝ) ^ σ ≤ (fieldSize 3 N ^ ν N : ℕ)) (c : ℕ) : Solvable good a (threeSum c) := by
  classical
  have := length.nonneg
  have := Grows.length
  obtain ⟨m, d, code, _, _, _, _, _, spec⟩ := exists_vector_codes 3 (by decide) fun N => N ^ c
  have vectors : Fast a fun N (v : Fin 3 → Fin N → Bounded (N ^ c)) carries t i => code N (carries, v t i) :=
    Fast.of_local
  have answers := Computes.each vectors (lists.computes_vectors counting listing le long d)
  refine Solvable.of_computes (answers.step fun _ _ yes => Decidable.decide (∃ carries, yes carries))
    (.of_forall fun N v _ => decide_eq_true_iff.trans ?_)
  -- Three integers add up to zero exactly if their vectors do, for some pattern of carries.
  have three (i j k : Fin N) : (v 0 i + v 1 j + v 2 k : ℤ) = 0 ↔
      ∃ carries, code N (carries, v 0 i) + code N (carries, v 1 j) + code N (carries, v 2 k) = 0 := by
    have := spec N (fun t : Fin 3 => (v t (![i, j, k] t) : ℤ)) (Fintype.card_fin 3) fun t => (v t _).2
    simp only [Fin.sum_univ_three] at this
    exact this
  simp only [HasZeroSum, three]
  exact ⟨fun ⟨carries, i, j, k, h⟩ => ⟨i, j, k, carries, h⟩, fun ⟨i, j, k, carries, h⟩ => ⟨carries, i, j, k, h⟩⟩

end MerklePuzzles
