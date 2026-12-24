import Mathlib

/-!
# Dividing the binary digits among three parts (Lemma C.1)

The digit positions form the cyclic group `ZMod e`, and `J y` is the part that contains the position `y`. Each part must
contain a translate of every small set.

The paper divides the digits at random. Here the partition is explicit. Each part owns a few large primes, and takes
their multiples. By the Chinese remainder theorem, a small set can be moved so that each of its members is a multiple
of a prime of one chosen part, and of no prime of the other two.
-/

namespace Tanner.Twists
open Finset

/-- Any `r` cyclic shifts of one part share `L` consecutive positions, `y₀ - L, …, y₀ - 1`. -/
def SharesRuns {e : ℕ} (J : ZMod e → ZMod 3) (r L : ℕ) : Prop :=
  ∀ (k : ZMod 3) (s : Fin r → ZMod e), ∃ y₀, ∀ p, ∀ l ∈ Icc 1 L, J (y₀ - (l : ℕ) - s p) = k

/-- So do fewer shifts. -/
theorem SharesRuns.of_le {e r r' L : ℕ} {J : ZMod e → ZMod 3} (hJ : SharesRuns J r L) (hr : r' ≤ r) :
    SharesRuns J r' L := fun k s =>
  (hJ k (Function.extend (Fin.castLE hr) s 0)).imp fun _ runs p => by
    simpa only [(Fin.castLE_injective hr).extend_apply] using runs (Fin.castLE hr p)

/-- There are as many large moduli as we like for which the numbers below some `M` take all combinations of residues. -/
theorem exists_independent_moduli (ι : Type) [Fintype ι] (n : ℕ) :
    ∃ (m : ι → ℕ) (M : ℕ), (∀ i, n < m i) ∧ ∀ c : ∀ i, ZMod (m i), ∃ y < M, ∀ i, (y : ZMod (m i)) = c i := by
  have infinite : {p | n < p ∧ p.Prime}.Infinite := Set.infinite_of_forall_exists_gt fun a => by
    obtain ⟨p, large, prime⟩ := Nat.exists_infinite_primes (a + n + 1)
    exact ⟨p, ⟨by omega, prime⟩, by omega⟩
  let m := (Fintype.equivFin ι).toEmbedding.trans (Fin.valEmbedding.trans infinite.natEmbedding)
  refine ⟨fun i => m i, ∏ i, (m i).1, fun i => (m i).2.1, fun c => ?_⟩
  have (i : ι) : NeZero (m i).1 := ⟨(m i).2.2.ne_zero⟩
  have : NeZero (∏ i, (m i).1) := ⟨prod_ne_zero_iff.2 fun i _ => NeZero.ne _⟩
  obtain ⟨y, rfl⟩ := (ZMod.prodEquivPi (fun i => (m i).1) fun i j hij =>
    (Nat.coprime_primes (m i).2.2 (m j).2.2).2 fun h => hij (m.injective (Subtype.ext h))).surjective c
  exact ⟨y.val, y.val_lt, fun i => (ZMod.natCast_val y).trans (ZMod.prodEquivPi_apply _ _ y i).symm⟩

/-- A partition of the integers in which every part contains a nearby translate of every set of a given size. -/
theorem exists_partition_of_integers (ι : Type) [Fintype ι] :
    ∃ (J : ℤ → ZMod 3) (M : ℕ), ∀ (k : ZMod 3) (a : ι → ℤ), ∃ y < M, ∀ p, J ((y : ℕ) + a p) = k := by
  classical
  obtain ⟨m, M, large, solve⟩ := exists_independent_moduli (ZMod 3 × ι) (Fintype.card ι)
  refine ⟨fun y => if h : ∃ v, (y : ZMod (m v)) = 0 then h.choose.1 else 0, M, fun k a => ?_⟩
  have avoid (v) : ∃ c : ZMod (m v), ∀ p, -(a p : ZMod (m v)) ≠ c := by
    have : NeZero (m v) := ⟨(large v).ne_bot⟩
    by_contra! onto
    exact (large v).not_ge (ZMod.card (m v) ▸ Fintype.card_le_of_surjective _ onto)
  choose c hc using avoid
  obtain ⟨y, near, hy⟩ := solve fun v => if v.1 = k then -(a v.2 : ZMod (m v)) else c v
  refine ⟨y, near, fun p => ?_⟩
  have own : ∃ v, ((y + a p : ℤ) : ZMod (m v)) = 0 := ⟨(k, p), by simp [hy]⟩
  have only (v) (hv : ((y + a p : ℤ) : ZMod (m v)) = 0) : v.1 = k := by
    by_contra other
    rw [Int.cast_add, Int.cast_natCast, hy, ite_eq_right other] at hv
    exact hc v p (neg_eq_of_add_eq_zero_left hv)
  exact (dite_eq_left own).trans (only _ own.choose_spec)

/-- **Lemma C.1.** For large `e`, the digits can be divided so that any `r` shifts of a part share a run of length
`L`. -/
theorem exists_sharesRuns (r L : ℕ) : ∃ e₀, ∀ e > e₀, ∃ J : ZMod e → ZMod 3, SharesRuns J r L := by
  -- Each position is listed twice, because a translate of it may or may not wrap around.
  obtain ⟨J, M, hJ⟩ := exists_partition_of_integers (Fin r × Icc 1 L × Bool)
  refine ⟨M, fun e he => ⟨fun y => J y.val, fun k s => ?_⟩⟩
  have : NeZero e := ⟨by omega⟩
  obtain ⟨y, near, hy⟩ := hJ k fun v => (-(v.2.1.1 : ZMod e) - s v.1).val - if v.2.2 then (e : ℤ) else 0
  refine ⟨y, fun p l hl => ?_⟩
  have both := fun wraps => hy (p, ⟨l, hl⟩, wraps)
  dsimp only at both ⊢
  rw [sub_eq_add_neg (y : ZMod e), add_sub_assoc, ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
  have small := (-(l : ZMod e) - s p).val_lt
  generalize (-(l : ZMod e) - s p).val = a at both small
  rcases Nat.lt_or_ge (y + a) e with stays | wraps
  · rw [Nat.mod_eq_of_lt stays]
    simpa using both false
  · rw [Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt (by omega), ← both true, ite_eq_left rfl]
    exact congrArg J (by omega)

end Tanner.Twists
