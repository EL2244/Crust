import KRW.Elementary.Design
import KRW.Elementary.Depth

/-!
# Does a codeword differ from one of the selected rows of a table?

This is the function `g_T` of Definition B.4, in the monotone form that the paper calls `g_T⁺`. Each bit of the codeword comes on
two wires: `y j b` says that bit `j` is `b`. If exactly one wire of each pair is on, the function is `g_T` itself
(`differs_word`). So one sharing lemma and one count of depths serve both the monotone example and the explicit one.
-/

noncomputable section

namespace KRW.Elementary

open Complexity

variable {K : Type} [Fintype K] {q r : ℕ} (S : Design K q r)

/-- Both wires of some bit are on. -/
def Clash (y : K → F2 → Prop) : Prop := ∃ j, y j 0 ∧ y j 1

omit [Fintype K] in
theorem eq_of_not_clash {y : K → F2 → Prop} (h : ¬ Clash y) {j : K} {b c : F2} (hb : y j b) (hc : y j c) : b = c := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one c with rfl | rfl
  exacts [rfl, (h ⟨j, hb, hc⟩).elim, (h ⟨j, hc, hb⟩).elim, rfl]

namespace Design

/-- The wires of some codeword are on. -/
def Spells (y : K → F2 → Prop) : Prop := ∃ w, S.IsCodeword w ∧ ∀ j, y j (w j)

/-- The value is `P` if the wires carry a codeword, 1 if there is a clash, and 0 otherwise. -/
def Guarded (y : K → F2 → Prop) (P : Prop) : Prop := Clash y ∨ S.Spells y ∧ P

/-- The function: the codeword `y` differs from a row of `T` that is selected by `a`. -/
def Differs (T : K → K → F2) (a : K → Prop) (y : K → F2 → Prop) : Prop := S.Guarded y (∃ i, a i ∧ ∃ j, y j (T i j + 1))

/-- The same question, asked at the one coordinate `j`. -/
def DiffersAt (T : K → K → F2) (a : K → Prop) (y : K → F2 → Prop) (j : K) : Prop := S.Guarded y (∃ i, a i ∧ y j (T i j + 1))

section Logic

variable {S} {T : K → K → F2} {a : K → Prop} {y : K → F2 → Prop} {w : K → F2} {P : Prop}

theorem guarded_word : S.Guarded (w · = ·) P ↔ S.IsCodeword w ∧ P := by
  have : ¬ Clash (w · = ·) := fun ⟨_, h0, h1⟩ => zero_ne_one (h0.symm.trans h1)
  simp [Guarded, Spells, this, ← funext_iff]

theorem differs_word : S.Differs T a (w · = ·) ↔ S.IsCodeword w ∧ ∃ i, a i ∧ w ≠ T i := by
  have : ∀ b c : F2, b = c + 1 ↔ b ≠ c := by decide
  simp only [Differs, guarded_word, this, Function.ne_iff]

/-- Codewords that differ somewhere differ often. -/
theorem oneSided_mismatch (clean : ¬ Clash y) (spells : S.Spells y) (hw : S.IsCodeword w) :
    OneSided q (∃ j, y j (w j + 1)) fun j => y j (w j + 1) := by
  obtain ⟨v, hv, on⟩ := spells
  refine ⟨fun ⟨j, hj⟩ => (S.distance v w hv hw ?_).mono fun j ne => F2.add_one_eq_of_ne ne ▸ on j, fun j hj => ⟨j, hj⟩⟩
  rintro rfl
  simpa using eq_of_not_clash clean hj (on j)

/-- Comparing at one coordinate computes the function with one-sided error. -/
theorem oneSided_differs (rows : ∀ i, S.IsCodeword (T i)) : OneSided q (S.Differs T a y) (S.DiffersAt T a y) := by
  by_cases clash : Clash y
  · have : 0 < Fintype.card K := Fintype.card_pos_iff.2 ⟨clash.choose⟩
    exact ⟨fun _ => ⟨.univ, (Nat.lt_mul_iff_one_lt_left this).2 S.two_le, fun _ _ => .inl clash⟩, fun _ _ => .inl clash⟩
  · unfold Differs DiffersAt Guarded
    simp only [clash, false_or]
    exact .provided fun spells => .any fun i => .provided fun _ => oneSided_mismatch clash spells (rows i)

/-- **Lemma B.6.** If the selecting bits are themselves computed with one-sided error, then their trials and the comparison
with `y` share one OR over the edges of the expander. -/
theorem shared_iff {h : K → K → Prop} (rows : ∀ i, S.IsCodeword (T i)) (ha : ∀ i, OneSided q (a i) (h i)) :
    S.Guarded y (∃ j l b, y j (b + 1) ∧ ∃ i, T i j = b ∧ h i (S.neighbour j l)) ↔ S.Differs T a y := by
  unfold Differs Guarded
  by_cases clash : Clash y
  · simp only [clash, true_or]
  refine or_congr_right (and_congr_right fun spells => ?_)
  have edge (i : K) := S.exists_edge_iff (oneSided_mismatch clash spells (rows i)) (ha i)
  constructor
  · rintro ⟨j, l, _, hy, i, rfl, hi⟩
    exact ⟨i, ((edge i).1 ⟨j, l, hy, hi⟩).symm⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, l, hy, hi⟩ := (edge i).2 hi.symm
    exact ⟨j, l, _, hy, i, rfl, hi⟩

/-- Without a clash, the checks of the code can be made on the wires, and monotonely. -/
theorem spells_iff (clean : ¬ Clash y) :
    S.Spells y ↔ (∀ j, ∃ b, y j b) ∧ ∀ side j, ∃ p, S.accepts p ∧ ∀ l, y (S.window side j l) (p l) := by
  refine ⟨fun ⟨w, hw, on⟩ => ⟨fun j => ⟨_, on j⟩, fun side j => ⟨_, hw side j, fun _ => on _⟩⟩, fun ⟨filled, checks⟩ => ?_⟩
  choose w on using filled
  refine ⟨w, fun side j => ?_, on⟩
  obtain ⟨p, hp, hy⟩ := checks side j
  rwa [funext fun l => eq_of_not_clash clean (on _) (hy l)]

end Logic

/-! ## Depths

The number of coordinates is at most `2^ℓ`, and the inputs of the function are themselves given by formulas. -/

/-- The constant in `log k + O(1)`. -/
def _root_.KRW.Elementary.overhead (q r : ℕ) : ℕ := 2 * q + r + 5

variable {ι : Type} {monotone : Bool} {ℓ d d' : ℕ} {T : (ι → Bool) → K → K → F2} {a : (ι → Bool) → K → Prop}
  {y : (ι → Bool) → K → F2 → Prop} (hK : Fintype.card K ≤ 2 ^ ℓ)

private theorem card_fin_le (n : ℕ) : Fintype.card (Fin n) ≤ 2 ^ n := (Fintype.card_fin n).trans_le Nat.lt_two_pow_self.le

private theorem card_F2_le : Fintype.card F2 ≤ 2 ^ 1 := le_rfl

include hK

open HasFormula in
theorem hasFormula_guarded {P : (ι → Bool) → Prop} (hy : ∀ j b, HasFormula monotone d (y · j b))
    (hP : HasFormula monotone d' P) : HasFormula monotone (max (d + ℓ + 2 * q + 3) d' + 2) fun x => S.Guarded (y x) (P x) := by
  have clash := any hK fun j => (hy j 0).and (hy j 1)
  have filled := all hK fun j => any card_F2_le (hy j)
  have checks := all (κ := Bool) (k := 1) le_rfl fun side => all hK fun j => any (k := q) (by simp) fun p : Fin q → F2 =>
    (const (S.accepts p)).and (all (card_fin_le q) fun l => hy (S.window side j l) (p l))
  refine ((clash.or ((filled.and checks).and hP)).mono (by omega)).congr fun x => ?_
  by_cases clash : Clash (y x)
  · exact iff_of_true (.inl clash) (.inl clash)
  · exact or_congr_right (and_congr_left' (spells_iff clash).symm)

/-- One trial adds `log k + O(1)`. -/
theorem hasFormula_differsAt (hT : ∀ i j b, HasFormula monotone d (T · i j = b)) (ha : ∀ i, HasFormula monotone d (a · i))
    (hy : ∀ j b, HasFormula monotone d (y · j b)) (j : K) :
    HasFormula monotone (d + ℓ + overhead q r) fun x => S.DiffersAt (T x) (a x) (y x) j :=
  ((S.hasFormula_guarded hK hy (HasFormula.any hK fun i =>
    (ha i).and (HasFormula.any card_F2_le fun b => (hT i j b).and (hy j (b + 1))))).mono (by unfold overhead; omega)).congr
      fun x => by simp only [DiffersAt, exists_eq_left']

open HasFormula in
/-- The formula of Lemma B.6 has the inner trials `2 log k` levels below the root, and `y` only `log k` levels below it. -/
theorem hasFormula_shared {h : (ι → Bool) → K → K → Prop} (hT : ∀ i j b, HasFormula monotone d (T · i j = b))
    (hh : ∀ i j, HasFormula monotone d (h · i j)) (hy : ∀ j b, HasFormula monotone (d + ℓ) (y · j b)) :
    HasFormula monotone (d + 2 * ℓ + overhead q r) fun x =>
      S.Guarded (y x) (∃ j l b, y x j (b + 1) ∧ ∃ i, T x i j = b ∧ h x i (S.neighbour j l)) :=
  (S.hasFormula_guarded hK hy (any hK fun j => any (card_fin_le r) fun l => any card_F2_le fun b =>
    (hy j (b + 1)).and (any hK fun i => (hT i j b).and (hh i (S.neighbour j l))))).mono (by unfold overhead; omega)

end Design

end KRW.Elementary
