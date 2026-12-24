import CircuitBounds.Switching.CanonicalTree
import CircuitBounds.Switching.Encoding
import CircuitBounds.Switching.Hybrid
/-!
# Proof of the switching lemma (Section 12)

Take the terms of a DNF that avoid one share index, and fix the keys of all other indices. The masked circuit then enters
only through the two properties in `Switching/Cells.lean`: each variable reads one cell, and the records of each block are
made from its own pseudorandom string. From these, Håstad's switching lemma is proved in the derandomized form of Trevisan
and Xue.

1. `CanonicalTree`: if the canonical procedure has no long path, a few questions settle the DNF.
2. `Encoding`: for uniform records, the expected number of long paths is tiny.
3. `Tests` and `Hybrid`: it is hardly larger for the real records.

A block has at least `128 k` cells here, where the paper has `64 k`.
-/
noncomputable section
namespace CircuitBounds.Switching

/-- The number `Q` of candidates, the number of conceivable paths and the size of the CNFs are all `2^O(h²k)`. -/
theorem sizes_le {h k Q N : ℕ} (c : ℕ) (pos : 0 < h) (hk : h ≤ k) (kh : k ≤ 21 * h ^ 2) (cells : N ≤ 2 ^ h * 2 ^ h * 2 ^ h)
    (candidates : Q ≤ (4 * N + 1) ^ k) :
    Q * 2 ^ (k * (c * k)) ≤ 2 ^ ((21 * c + 13) * (h ^ 2 * k)) ∧
      (1 + Q * 8 ^ k) ^ h * 2 ^ h * 2 ^ (h + 1) ≤ 2 ^ ((21 * c + 13) * (h ^ 2 * k)) := by
  have first : k ≤ h * k := Nat.le_mul_of_pos_left k pos
  have second : h * k ≤ h ^ 2 * k := Nat.mul_le_mul_right k (Nat.le_self_pow two_ne_zero h)
  have plus_one {a e : ℕ} (le : a ≤ 2 ^ e) : a + 1 ≤ 2 ^ (e + 1) := by have := Nat.two_pow_pos e; omega
  have choices : 4 * N + 1 ≤ 2 ^ (6 * h) :=
    (plus_one (e := 3 * h + 2) ((Nat.mul_le_mul_left 4 cells).trans_eq (by ring))).trans
      (Nat.pow_le_pow_right two_pos (by omega))
  have few : Q ≤ 2 ^ (6 * h * k) := candidates.trans ((Nat.pow_le_pow_left choices k).trans_eq (pow_mul ..).symm)
  have steps : 1 + Q * 8 ^ k ≤ 2 ^ (10 * (h * k)) := by
    rw [Nat.add_comm]
    refine (plus_one (e := 6 * h * k + 3 * k) ?_).trans (Nat.pow_le_pow_right two_pos (by linarith))
    rw [pow_add, pow_mul 2 3]
    exact Nat.mul_le_mul_right _ few
  constructor
  · calc _ ≤ 2 ^ (6 * h * k) * 2 ^ (k * (c * (21 * h ^ 2))) := by gcongr
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by linarith)
  · calc _ ≤ (2 ^ (10 * (h * k))) ^ h * 2 ^ h * 2 ^ (h + 1) := by gcongr
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (by linarith [Nat.zero_le (c * (h ^ 2 * k))])

/-- **Lemma 10.2(b), for one group of terms.** Each gate `g` has a key `κ g`, from which it makes bits that are
`O(h⁴k²)`-wise independent. The keys determine the records and the projection. If each variable of a `k`-DNF reads a cell
that does not depend on the keys, then `3h` questions settle the DNF, except with probability `2⁻ʰ`. -/
theorem group_becomes_simple (c : ℕ) : ∃ D₀ : ℕ, ∀ {h k : ℕ}, 0 < h → h ≤ k → k ≤ 21 * h ^ 2 →
    ∀ {A G Bit Pos Tag Key V V' : Type} [Fintype A] [Nonempty A] [Fintype G] [Nonempty G] [LinearOrder G] [Finite Bit]
      [Fintype Pos] [Nonempty Pos] [Finite Tag] [Nonempty Tag] [Finite Key] [Nonempty Key],
    Fintype.card A ≤ 2 ^ h → Fintype.card G ≤ 2 ^ h → Fintype.card Pos ≤ 2 ^ h → 128 * k ≤ Fintype.card Pos →
    ∀ (string : Key → A × Bit → Bool) (records : (G → A × Bit → Bool) → Table (A × G) Pos Tag),
    (law string).KWiseUniform (D₀ * h ^ 4 * k ^ 2) → FreshRecords records (c * k) →
    ∀ (Ψ : Constraints V) (ρ : (G → Key) → Projection V' V) (free : (G → Key) → A × G → FreeCell Ψ) (F : DNF V'),
    (∀ θ ∈ F, θ.length ≤ k) →
    (∀ θ ∈ F, ∀ v b, .lit v b ∈ θ → ∃ R : Reading (A × G) Pos Tag, ∀ κ,
      R.Gives (records fun g => string (κ g)) (free κ) ((ρ κ).values · v)) →
    ((unif (G → Key)).pr fun κ => ¬(F.project (ρ κ)).IsSimple Ψ (3 * h)) ≤ 1 / 2 ^ h := by
  refine ⟨441 * (21 * c + 13) ^ 2, ?_⟩
  intro h k pos hk kh A G Bit Pos Tag Key V V' _ _ _ _ _ _ _ _ _ _ _ _ inputs gates positions large string records
    independent fresh Ψ ρ free F narrow reads
  have := Classical.decEq A
  have := Classical.decEq Pos
  have readings (v : V') : ∃ R : Reading (A × G) Pos Tag, ∀ θ ∈ F, ∀ b, .lit v b ∈ θ → ∀ κ,
      R.Gives (records fun g => string (κ g)) (free κ) ((ρ κ).values · v) := by
    by_cases occurs : ∃ θ ∈ F, ∃ b, .lit v b ∈ θ
    · obtain ⟨θ, hθ, b, mem⟩ := occurs
      exact (reads θ hθ v b mem).imp fun _ gives _ _ _ _ => gives
    · exact ⟨⟨Classical.arbitrary _, fun _ _ => false⟩, fun θ hθ b mem => (occurs ⟨θ, hθ, b, mem⟩).elim⟩
  choose reading gives using readings
  obtain ⟨all, candidates, few⟩ := exists_allCandidates ((A × G) × Pos) k
  obtain ⟨clauses, paths⟩ := sizes_le c pos hk kh (by simp only [Fintype.card_prod]; gcongr) few
  have fools := fresh.fools (k := k) independent (Nat.mul_pos (by omega) (Nat.mul_pos (by positivity) (by omega)))
    (le_of_eq (by ring)) clauses
  generalize (21 * c + 13) * (h ^ 2 * k) = s at fools paths
  have loss : (1 + all.length * 8 ^ k : ℝ) ^ h * (Fintype.card G / 2 ^ s) ≤ 1 / 2 ^ (h + 1) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ gates)).trans paths
  let N (z : Table (A × G) Pos Tag) : ℝ := z.longPaths (validFor F reading) all h
  calc ((unif (G → Key)).pr fun κ => ¬(F.project (ρ κ)).IsSimple Ψ (3 * h))
    _ ≤ (unif (G → Key)).ex fun κ => N (records fun g => string (κ g)) := by
        refine Law.pr_le_ex _ (fun _ => Nat.cast_nonneg _) fun κ hard => Nat.one_le_cast.2 (Nat.pos_of_ne_zero ?_)
        exact fun short => hard (simple_of_no_long_path narrow candidates (fun θ hθ v b mem => gives v θ hθ b mem κ) short)
    _ ≤ (unif _).ex N + 1 / 2 ^ (h + 1) :=
        (fools.longPaths_le (by positivity) validFor_local candidates.narrow h).trans (add_le_add le_rfl loss)
    _ ≤ 1 / 4 ^ h + 1 / 2 ^ (h + 1) := add_le_add (longPaths_ideal _ candidates.narrow large h) le_rfl
    _ ≤ 1 / 2 ^ (h + 1) + 1 / 2 ^ (h + 1) := by
        refine add_le_add (one_div_le_one_div_of_le (by positivity) ?_) le_rfl
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ one_le_two (by omega)
    _ = 1 / 2 ^ h := by ring

end CircuitBounds.Switching
