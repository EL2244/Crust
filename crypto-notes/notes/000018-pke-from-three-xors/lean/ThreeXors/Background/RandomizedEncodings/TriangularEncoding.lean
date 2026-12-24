import ThreeXors.Background.RandomizedEncodings.ShapeOfTriangularEncoding
import ThreeXors.Background.RandomizedEncodings.UnitriangularMatrices

/-! # The encoding of Ishai and Kushilevitz

The construction of Lemma 12.35. The encoding `triEnc` of a path sum consists of the entries above the diagonal of G₁(1
+ A)G₂, where A holds the edge labels and the unitriangular matrices G₁, G₂ hold the coins. Here G₂ has coins only in
its last column, so that each entry but the corner has a coin of its own. Decoding is correct, and each coin occurs only
in its own entry and in later ones (`triEnc_spec`). -/

open scoped Classical

noncomputable section

namespace Pke.Alg

variable {B : ℕ}

/-- The entry of `G₁ (1 + A) G₂` at `(u, v)`, with its own coin left out. -/
def triRest (g A : Fin (B + 1) → Fin (B + 1) → F2) (u v : Fin (B + 1)) : F2 :=
  ∑ k, ∑ k', ((if u = k then 1 else 0) + if u < k ∧ k < Fin.last B ∧ k < v then g u k else 0)
    * ((if k = k' then 1 else 0) + if k < k' then A k k' else 0)
    * ((if k' = v then 1 else 0) + if v = Fin.last B ∧ u < k' ∧ k' < Fin.last B then g k' (Fin.last B) else 0)

/-- Above the diagonal, each entry of `G₁ (1 + A) G₂` equals `triRest` plus its own coin; the corner has no coin. -/
private theorem unitri_mul_apply (g A : Fin (B + 1) → Fin (B + 1) → F2) {u v : Fin (B + 1)} (huv : u < v) :
    (unitri (fun a k => if k < Fin.last B then g a k else 0) * unitri A
        * unitri (fun k b => if b = Fin.last B ∧ 0 < k then g k b else 0)) u v
      = (if u = 0 ∧ v = Fin.last B then 0 else g u v) + triRest g A u v := by
  -- In the last column the entry's own coin is the term `(u, u)`, and in every other column it is the term `(v, v)`.
  obtain ⟨w, hw⟩ : ∃ w, w = if v = Fin.last B then u else v := ⟨_, rfl⟩
  have hown : (if u = 0 ∧ v = Fin.last B then 0 else g u v)
      = ∑ k, ∑ k', if k' = w then (if k = w then (if u = 0 ∧ v = Fin.last B then 0 else g u v) else 0) else 0 := by
    simp
  rw [hown, triRest, ← Finset.sum_add_distrib]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k' _ => ?_
  simp only [unitri_apply]
  have hv := Fin.le_last v
  have hu := Fin.zero_le u
  grind

/-- The path sum is unchanged by the encoding, and the corner contributes to it with coefficient `1`. -/
theorem pathSum_eq_triRest (hB : 1 ≤ B) (g A : Fin (B + 1) → Fin (B + 1) → F2) :
    pathSum A = pathSum (fun u v => if u = 0 ∧ v = Fin.last B then 0 else g u v + triRest g A u v)
      + triRest g A 0 (Fin.last B) := by
  have hl : (0 : Fin (B + 1)) < Fin.last B := by rw [Fin.lt_def]; exact hB
  rw [← pathSum_unitri_mul (C := fun a k => if k < Fin.last B then g a k else 0)
    (D := fun k b => if b = Fin.last B ∧ 0 < k then g k b else 0) A (by simp) (by simp),
    pathSum_eq_add_corner hB, unitri_mul_apply g A hl, ite_eq_left ⟨rfl, rfl⟩, zero_add]
  congr 1
  refine nodeSum_congr fun u v huv _ => ?_
  rw [unitri_mul_apply g A huv]
  split_ifs
  · rfl
  · rfl

/-- The matrix position at which an entry sits. -/
def entryPos (o : Entry B) : Pair B := o.getD (0, Fin.last B)

/-- For the entry o at the position (u, v), the term (a, b) is `G₁ u a * (1 + A) a b * G₂ b v`. It occurs in the
encoding if the decoder reads the entry, no factor is identically zero, and the term is not the entry's own coin. -/
def TermOccurs (o : Entry B) (t : Pair B) : Prop :=
  o ≠ some (0, Fin.last B) ∧ (entryPos o).1 < (entryPos o).2
    ∧ (entryPos o).1 ≤ t.1 ∧ t.1 ≤ t.2 ∧ t.2 ≤ (entryPos o).2 ∧ t.1 ≠ (entryPos o).2
    ∧ (t.2 = (entryPos o).2 ∨ (entryPos o).2 = Fin.last B ∧ (entryPos o).1 < t.2)

instance (o : Entry B) (t : Pair B) : Decidable (TermOccurs o t) := by unfold TermOccurs; infer_instance

/-- The encoding. Its entries are ordered column by column, the last column from the bottom up, so that the corner comes
last. -/
def triEnc (B : ℕ) : TriEnc B where
  rank o := o.elim (2 * B + 1) fun p => if p.2 = Fin.last B then 2 * B - p.1 else p.2
  lab o t := if TermOccurs o t ∧ t.1 < t.2 then some t else none
  cst o t := if TermOccurs o t then 1 else 0
  co1 o t := if TermOccurs o t ∧ t.1 ≠ (entryPos o).1 then some ((entryPos o).1, t.1) else none
  co2 o t := if TermOccurs o t ∧ t.2 ≠ (entryPos o).2 then some (t.2, Fin.last B) else none

/-- For an entry above the diagonal, the sum of its terms is `triRest`. -/
theorem sum_term_triEnc (L g : Pair B → F2) {o : Entry B} (ho : o ≠ some (0, Fin.last B))
    (hlt : (entryPos o).1 < (entryPos o).2) :
    ∑ t, (triEnc B).term L g o t
      = triRest (fun u v => g (u, v)) (fun u v => L (u, v)) (entryPos o).1 (entryPos o).2 := by
  rw [triRest, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  simp only [TriEnc.term, triEnc, TermOccurs, ho, hlt, ne_eq, not_false_eq_true, true_and]
  generalize (entryPos o).1 = u at *
  generalize (entryPos o).2 = v at *
  have hv := Fin.le_last v
  grind

/-- Decoding yields the path sum plus the mask `y`. -/
theorem triDec_entry (L g : Pair B → F2) (y : F2) :
    triDec ((triEnc B).entry L g y) = pathSum (fun u v => L (u, v)) + y := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · have hzero : ∀ t, (triEnc 0).term L g none t = 0 := fun t => by simp [TriEnc.term, triEnc, TermOccurs, entryPos]
    simp [triDec, triBody, TriEnc.entry, hzero, pathSum, add_comm]
  have hl : (0 : Fin (B + 1)) < Fin.last B := by rw [Fin.lt_def]; exact hB
  have hrest : (triBody fun p => (triEnc B).entry L g y (some p))
      = triBody fun p => g p + triRest (fun u v => g (u, v)) (fun u v => L (u, v)) p.1 p.2 := by
    refine nodeSum_congr fun u v huv _ => ?_
    split_ifs with h
    · rfl
    · exact congrArg _ (sum_term_triEnc L g (o := some (u, v)) (by simpa using h) huv)
  rw [triDec, hrest, triBody, pathSum_eq_triRest hB (fun u v => g (u, v)) (fun u v => L (u, v)), TriEnc.entry,
    sum_term_triEnc L g (o := none) (by simp) hl]
  simp only [Option.elim_none, entryPos, Option.getD_none]
  abel

/-- A coin appears only in later entries, and decoding is correct. -/
theorem triEnc_spec (B : ℕ) : (triEnc B).Spec where
  rank_co1 o t c h := by
    simp only [triEnc, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨⟨-, -, h1, h2, h3, h4, -⟩, h5⟩, rfl⟩ := h
    have hv := Fin.le_last (entryPos o).2
    rcases o with _ | ⟨u, v⟩ <;> simp only [triEnc, entryPos, Option.getD, Option.elim] at * <;> grind
  rank_co2 o t c h := by
    simp only [triEnc, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨⟨-, -, -, -, h1, -, h2⟩, h3⟩, rfl⟩ := h
    rcases o with _ | ⟨u, v⟩ <;> simp only [triEnc, entryPos, Option.getD, Option.elim] at * <;> grind
  dec_entry := triDec_entry

/-- The encoding `triEnc` meets the requirements, for each number of nodes. -/
theorem triStatement : TriangularEncodingsExist := fun B => ⟨triEnc B, triEnc_spec B⟩

end Pke.Alg
