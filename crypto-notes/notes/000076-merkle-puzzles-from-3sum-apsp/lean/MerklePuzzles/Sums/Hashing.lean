import MerklePuzzles.Cost.Search
import MerklePuzzles.Sums.Triples
import Shared.Probability.RandomLinear

/-!
# From lists to arrays (Lemma 11.3(a))

Each vector is stored at the place given by a random linear hash. If three vectors add up to zero, then so do their
places. The paper marks a place that no vector claims as void. Here it is filled with any vector of the list, which
cannot create a solution.
-/

noncomputable section
namespace MerklePuzzles.Sums
open Matrix

section
variable {G V K : Type} [AddCommGroup G] [AddCommGroup V] {n : ℕ}

/-- Some three vectors, one from each list, add up to zero. -/
def HasZeroSum (v : Fin 3 → Fin n → V) : Prop := ∃ i j k, v 0 i + v 1 j + v 2 k = 0

/-- Each place of the array `t` holds the first vector of the list `t` with this hash. -/
def arrange (hash : V → G) (v : Fin 3 → Fin n → V) : Table (Fin 3) G V := fun e =>
  (first fun i => hash (v e.1 i) = e.2).elim (if h : 0 < n then v e.1 ⟨0, h⟩ else 0) (v e.1)

/-- A solution for the arrays is a solution for the lists. -/
theorem hasZeroSum_of_arrange (pos : 0 < n) {hash : V → G} {v : Fin 3 → Fin n → V} {j : G × G}
    (zero : (triples G).sum (arrange hash v) j = 0) : HasZeroSum v := by
  have listed (t : Fin 3) (z : G) : ∃ i, arrange hash v (t, z) = v t i := by
    rw [arrange]
    cases first fun i => hash (v (t, z).1 i) = (t, z).2
    exacts [⟨_, dite_eq_left pos⟩, ⟨_, rfl⟩]
  choose index entry using listed
  rw [triples_sum, entry, entry, entry] at zero
  exact ⟨_, _, _, zero⟩

omit [AddCommGroup G] in
/-- A vector that shares its hash with no other is found at its place. -/
theorem arrange_hash {hash : V → G} {v : Fin 3 → Fin n → V} {t : Fin 3} {i : Fin n}
    (alone : ∀ i', hash (v t i') = hash (v t i) → v t i' = v t i) : arrange hash v (t, hash (v t i)) = v t i := by
  simp only [arrange]
  rcases found : first fun i' => hash (v t i') = hash (v t i) with _ | i'
  · exact (first_eq_none.1 found i rfl).elim
  · exact alone i' (first_eq_some.1 found).1

/-- A solution survives unless one of its three vectors shares its hash with one of `n` others. -/
theorem pr_arrange_loses [Finite K] [Nonempty K] (hash : K → V →+ G) {p : ℝ} (nonneg : 0 ≤ p)
    (universal : ∀ u ≠ 0, ((unif K).pr fun k => hash k u = 0) ≤ p) {v : Fin 3 → Fin n → V} (yes : HasZeroSum v) :
    ((unif K).pr fun k => ∀ j, (triples G).sum (arrange (hash k) v) j ≠ 0) ≤ 3 * n * p := by
  obtain ⟨s, zero⟩ : ∃ s : Fin 3 → Fin n, v 0 (s 0) + v 1 (s 1) + v 2 (s 2) = 0 :=
    let ⟨i, j, k, h⟩ := yes
    ⟨![i, j, k], h⟩
  calc _ ≤ (unif K).pr fun k =>
          ∃ e : Fin 3 × Fin n, v e.1 e.2 ≠ v e.1 (s e.1) ∧ hash k (v e.1 e.2) = hash k (v e.1 (s e.1)) := by
        refine Law.pr_mono _ fun k lost => by_contra fun none => lost (hash k (v 0 (s 0)), hash k (v 1 (s 1))) ?_
        have kept (t : Fin 3) : arrange (hash k) v (t, hash k (v t (s t))) = v t (s t) :=
          arrange_hash fun i same => by_contra fun ne => none ⟨(t, i), ne, same⟩
        rw [triples_sum, ← map_add, ← map_neg, neg_eq_of_add_eq_zero_right zero, kept, kept, kept, zero]
    _ ≤ Fintype.card (Fin 3 × Fin n) * p := by
        refine Law.pr_exists_le_card_mul_const _ fun e => ?_
        by_cases same : v e.1 e.2 = v e.1 (s e.1)
        · exact (Law.pr_eq_zero _ fun _ h => h.1 same).trans_le nonneg
        · exact le_trans (Law.pr_mono _ fun k h => by rw [map_sub, h.2, sub_self]) (universal _ (sub_ne_zero.2 same))
    _ = _ := by simp

end

/-! ## A random linear hash -/

/-- The rows of two matrices. -/
abbrev HashKey (F : Type) (ν₀ ν₁ d : ℕ) : Type := (Fin ν₀ → Fin d → F) × (Fin ν₁ → Fin d → F)

variable {F : Type} [Field F] [Fintype F] {ν₀ ν₁ d : ℕ}

/-- A linear hash in two parts: the segment, and the place within it. -/
def linearHash (φ : HashKey F ν₀ ν₁ d) (u : Fin d → F) : (Fin ν₀ → F) × (Fin ν₁ → F) :=
  (fun i => φ.1 i ⬝ᵥ u, fun i => φ.2 i ⬝ᵥ u)

omit [Fintype F] in
theorem linearHash_add (φ : HashKey F ν₀ ν₁ d) (u u' : Fin d → F) :
    linearHash φ (u + u') = linearHash φ u + linearHash φ u' := by
  simp only [linearHash, dotProduct_add]; rfl

/-- The hash of a nonzero vector is zero as rarely as a uniform place is. -/
theorem pr_linearHash_eq_zero {u : Fin d → F} (ne : u ≠ 0) :
    ((unif (HashKey F ν₀ ν₁ d)).pr fun φ => linearHash φ u = 0) =
      1 / (Fintype.card F ^ ν₀ * Fintype.card F ^ ν₁) := by
  have rows (ν : ℕ) : ((unif (Fin ν → Fin d → F)).pr fun φ => ∀ i, φ i ⬝ᵥ u = 0) = 1 / Fintype.card F ^ ν := by
    rw [pr_unif_forall (· ⬝ᵥ u = 0), pr_eq_of_unif (law_dotProduct_left ne), Fintype.card_fin, _root_.one_div_pow]
  rw [← one_div_mul_one_div, ← rows, ← rows, ← Law.pr_prod_and, unif_prod_unif]
  exact Law.pr_congr _ fun φ => by simp [linearHash, Prod.ext_iff, funext_iff]

/-- With arrays of length `6 n`, the answer from `m` independent hashes is wrong with probability at most `2⁻ᵐ`. -/
theorem pr_hashes_wrong {n : ℕ} (pos : 0 < n) (room : 6 * n ≤ Fintype.card F ^ ν₀ * Fintype.card F ^ ν₁)
    (v : Fin 3 → Fin n → Fin d → F) (m : ℕ) :
    ((unif (Fin m → HashKey F ν₀ ν₁ d)).pr fun φ =>
      (∃ r j, (triples _).sum (arrange (linearHash (φ r)) v) j = 0) ≠ HasZeroSum v) ≤ (1 / 2) ^ m := by
  by_cases yes : HasZeroSum v
  · -- Each hash loses a solution with probability at most 1/2.
    have once : ((unif (HashKey F ν₀ ν₁ d)).pr fun φ =>
        ∀ j, (triples _).sum (arrange (linearHash φ) v) j ≠ 0) ≤ 1 / 2 := by
      have : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
      have room : (6 * n : ℝ) ≤ Fintype.card F ^ ν₀ * Fintype.card F ^ ν₁ := by exact_mod_cast room
      refine (pr_arrange_loses (fun φ : HashKey F ν₀ ν₁ d => .mk' (linearHash φ) (linearHash_add φ))
        (p := 1 / (Fintype.card F ^ ν₀ * Fintype.card F ^ ν₁)) (by positivity)
        (fun _ ne => (pr_linearHash_eq_zero ne).le) yes).trans ?_
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    refine le_trans ?_ (pow_le_pow_left₀ (Law.pr_nonneg ..) once m)
    conv_rhs => rw [← Fintype.card_fin m, ← pr_unif_forall]
    exact Law.pr_mono _ fun φ wrong r j zero => wrong (propext (iff_of_true ⟨r, j, zero⟩ yes))
  · -- No hash creates one.
    refine (Law.pr_eq_zero _ fun φ wrong => wrong (propext (iff_of_false ?_ yes))).trans_le (by positivity)
    exact fun ⟨_, _, zero⟩ => yes (hasZeroSum_of_arrange pos zero)

end MerklePuzzles.Sums
