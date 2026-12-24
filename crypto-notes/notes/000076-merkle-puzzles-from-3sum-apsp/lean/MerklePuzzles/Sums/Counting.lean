import MerklePuzzles.Cost.Calls
import MerklePuzzles.Sums.Radon
import MerklePuzzles.Vectors.Projections

/-!
# Zero sums of short vectors are quick to count (Lemma 11.4)

If the arrays of a table have length `L` and its entries take `K` values, then its triples of sum zero are counted at
the cost `L K` (Section 3.2), without being found. The paper counts them separately for each place of the third array.
Only their total is needed here, so a sum over the frequencies replaces the inverse transform.
-/

noncomputable section
namespace MerklePuzzles.Sums

/-- Vectors of `d` residues modulo `q`. They are both the places and the entries of the tables. -/
abbrev Vec (q d : ℕ) : Type := Fin d → ZMod q

variable [Scale] [Model] (q : ℕ → ℕ) [∀ N, Fact (q N).Prime] [Param q] [Small q] {a b : ℝ}

/-- **The fast Fourier transform** of a list of points costs as much as there are frequencies. -/
theorem fast_transform (I : ℕ → Type) [∀ N, Stored (I N)] [∀ N, Numbered (I N)] [∀ N, Fintype (I N)] [Index I]
    [list : Count I b] (h : ℕ → ℕ) [Param h] [Small h] [Grows (fun N => q N ^ h N) a] (le : b ≤ a) :
    Fast a fun N (p : I N → Vec (q N) (h N)) (k : Vec (q N) (h N) × ZMod (q N)) => transform p k.1 k.2 := by
  have := Count.nonneg I
  -- The state of the loop is the table of one stage.
  let state (N : ℕ) (p : I N → Vec (q N) (h N)) (t : ℕ) (k : Vec (q N) (h N) × ZMod (q N)) : ℕ := stage p t k.1 k.2
  -- The first stage says how often each point occurs.
  have start : Fast a fun N p => state N p 0 :=
    (Fast.tally (key := fun N (p : I N → Vec (q N) (h N)) i => (p i, (0 : ZMod (q N)))) (value := fun _ _ _ => 1)
      (query := fun N _ (k : Vec (q N) (h N) × ZMod (q N)) => k) Fast.of_local Fast.of_local Fast.of_local).of_eq
      fun N p => funext fun k => (stage_zero p k.1 k.2).symm
  -- No entry of a stage exceeds the length of the list.
  have short (N : ℕ) (p : I N → Vec (q N) (h N)) (t i : ℕ) : word (state N p t) i ≤ count (I N) := by
    rw [word_table]
    split_ifs
    · show (if _ then stage p t _ _ else 0) ≤ _
      split_ifs
      exacts [(stage_le ..).trans (card_eq_count _).le, Nat.zero_le _]
    · exact Nat.zero_le _
  -- Each entry of a later stage is a sum of `q` entries of the stage before.
  have loop := Fast.loop_of_bound h state
    (next := fun N (_, t, before) (z, c) =>
      if lt : t < h N then ∑ a, before (Function.update z ⟨t, lt⟩ a, c - z ⟨t, lt⟩ * a) else 0)
    start Fast.of_local (fun N p t lt => funext fun k => (dite_eq_left lt).trans (stage_succ p ⟨t, lt⟩ k.1 k.2).symm)
    list.grows.poly fun N p t _ => short N p t
  exact loop.of_eq fun N p => funext fun k => stage_last p k.1 k.2

/-- **The count,** for arrays of length `n ^ a` whose entries take `n ^ b` values. -/
theorem fast_count_zeros (ν κ : ℕ → ℕ) [Param ν] [Small ν] [Param κ] [Small κ] [places : Grows (fun N => q N ^ ν N) a]
    [values : Grows (fun N => q N ^ κ N) b] :
    Fast (a + b) fun N (W : Table (Fin 3) (Vec (q N) (ν N)) (Vec (q N) (κ N))) =>
      ∑ j, if (triples _).sum W j = 0 then 1 else 0 := by
  have := places.nonneg
  have := values.nonneg
  have : Grows (fun N => q N ^ (ν N + κ N)) (a + b) :=
    (Grows.mul (hf := places) (hg := values)).of_le fun _ => (pow_add ..).le
  -- Transform the three arrays.
  have one := fast_transform q (fun N => Vec (q N) (ν N)) (fun N => ν N + κ N) (a := a + b) (b := a) (by linarith)
  have transforms := (one.times fun _ => 3).call
    fun N (W : Table (Fin 3) (Vec (q N) (ν N)) (Vec (q N) (κ N))) t x => points W t x
  -- Multiply them. For each frequency, this gives the number of sums of three points that are orthogonal to it.
  have products := transforms.step fun N _ f (u : Vec (q N) (ν N + κ N)) =>
    ∑ c, (∑ c', f 0 (u, c') * f 1 (u, c - c')) * f 2 (u, 0 - c)
  -- The total over all frequencies determines the number of sums that are zero.
  have zeros := ((Fast.total (I := fun N => Vec (q N) (ν N + κ N))).comp products).step fun N _ total =>
    (q N * total / count (Vec (q N) (ν N + κ N)) - count ((Vec (q N) (ν N) × Vec (q N) (ν N)) × Vec (q N) (ν N))) /
      (q N - 1)
  refine zeros.of_eq fun N W => ?_
  rw [count_zeros_eq, ← Finset.card_filter, card_zeros, ZMod.card, card_eq_count, card_eq_count]
  congr 4
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [← transform_add]
  exact (Finset.card_filter ..).symm

end MerklePuzzles.Sums
