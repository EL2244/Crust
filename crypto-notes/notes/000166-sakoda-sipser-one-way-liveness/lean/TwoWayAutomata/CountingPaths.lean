import TwoWayAutomata.BoolMatrix
import Shared.Algebra.Fields.Defs
import Shared.Algebra.MvPolynomial.SchwartzZippel

/-!
# Linear algebra can count paths (Section 6)

Give the edges weights, and let each letter act by its weighted matrix. The result is a sum over the paths, so it is
zero on a word that is not live. Over `ℚ` the paths of a live word cannot cancel. Over `𝔽₂` they can, but on short words
random weights from a larger field prevent it.
-/

namespace TwoWayAutomata

open BoolMatrix Matrix Finset Module

variable {α ι F H : Type} [Field F] [Fintype ι] [DecidableEq ι]

/-! ## Products of matrices -/

/-- The row vector `ξ T(w₁) ⋯ T(wₘ)`. -/
def after (ξ : ι → F) (T : α → Matrix ι ι F) (w : List α) : ι → F := ξ ᵥ* (w.map T).prod

section
variable (ξ : ι → F) (T : α → Matrix ι ι F)

theorem after_nil : after ξ T [] = ξ := vecMul_one ξ

theorem after_concat (w : List α) (a : α) : after ξ T (w ++ [a]) = after ξ T w ᵥ* T a := by simp [after]

theorem after_concat_apply (w : List α) (a : α) (y : ι) : after ξ T (w ++ [a]) y = ∑ x, after ξ T w x * T a x y :=
  congrFun (after_concat ξ T w a) y

theorem after_take_succ {w : List α} {i : ℕ} (hi : i < w.length) :
    after ξ T (w.take (i + 1)) = after ξ T (w.take i) ᵥ* T w[i] := by
  rw [List.take_succ_eq_append_getElem hi, after_concat]

/-- The left end marker relates `b` to `b ξ`, each letter multiplies the vector by its matrix, and the right end marker
requires the vector to be zero. -/
def LinearSystem.ofMatrices : LinearSystem F α (ι → F) where
  leftEnd := .span F {(1, ξ)}
  letter a := (T a).vecMulLinear.graph
  rightEnd := ⊥

theorem LinearSystem.solvable_ofMatrices (w : List α) : (ofMatrices ξ T).Solvable w ↔ after ξ T w = 0 := by
  have left (η) : (1, η) ∈ (ofMatrices ξ T).leftEnd ↔ ξ = η := by simp [ofMatrices, Submodule.mem_span_singleton]
  have letter (a η ζ) : (η, ζ) ∈ (ofMatrices ξ T).letter a ↔ η ᵥ* T a = ζ := eq_comm
  simp only [Solvable, left, letter]
  constructor
  · rintro ⟨η, first, steps, last⟩
    have forced (i : ℕ) (hi : i ≤ w.length) : after ξ T (w.take i) = η i := by
      induction i with
      | zero => exact (after_nil ξ T).trans first
      | succ i ih => rw [after_take_succ ξ T hi, ih (Nat.le_of_succ_le hi), steps i hi]
    simpa using (forced _ le_rfl).trans last
  · exact fun zero => ⟨fun i => after ξ T (w.take i), (after_nil ξ T).symm, fun i hi => (after_take_succ ξ T hi).symm,
      by simpa [ofMatrices] using zero⟩

/-- Matrices over an extension field can be replaced by larger matrices over the base field. -/
theorem exists_matrices_over_subfield (F₀ : Type) [Field F₀] [Algebra F₀ F] [Finite F] {d : ℕ}
    (hd : Fintype.card ι * finrank F₀ F = d) :
    ∃ (ξ' : Fin d → F₀) (T' : α → Matrix (Fin d) (Fin d) F₀), ∀ w, after ξ' T' w = 0 ↔ after ξ T w = 0 := by
  let e : (ι → F) ≃ₗ[F₀] Fin d → F₀ := .ofFinrankEq _ _ (by rw [finrank_fin_fun, finrank_pi_fintype]; simpa using hd)
  let T' (a : α) :=
    (LinearMap.toMatrix' (e.toLinearMap ∘ₗ (T a).vecMulLinear.restrictScalars F₀ ∘ₗ e.symm.toLinearMap))ᵀ
  have same (w : List α) : after (e ξ) T' w = e (after ξ T w) := by
    induction w using List.reverseRecOn with
    | nil => rw [after_nil, after_nil]
    | append_singleton w a ih => rw [after_concat, after_concat, ih, vecMul_transpose, LinearMap.toMatrix'_mulVec]; simp
  exact ⟨e ξ, T', fun w => by rw [same, e.map_eq_zero_iff]⟩

variable {ξ T} in
/-- If the matrices have nonzero entries only along edges, then a word that is not live gives zero. -/
theorem after_eq_zero_of_not_live {layer : α → BoolMatrix H} (lane : ι → H)
    (along : ∀ a x y, T a x y ≠ 0 → (lane x, lane y) ∈ layer a) {w : List α} (dead : (w.map layer).prod = ∅) :
    after ξ T w = 0 := by
  have reached (w : List α) : ∀ y, after ξ T w y ≠ 0 → ∃ u, (u, lane y) ∈ (w.map layer).prod := by
    induction w using List.reverseRecOn with
    | nil => exact fun y _ => ⟨lane y, rfl⟩
    | append_singleton w a ih =>
      intro y hy
      rw [after_concat_apply] at hy
      obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hy
      obtain ⟨u, hu⟩ := ih x (left_ne_zero_of_mul hx)
      exact ⟨u, by simpa using ⟨lane x, hu, along a x y (right_ne_zero_of_mul hx)⟩⟩
  exact funext fun y => by simpa [dead] using reached w y

end

variable [Fintype H] [DecidableEq H] (layer : α → BoolMatrix H)

/-! ## Over the rationals -/

open Classical in
/-- A letter as a matrix of zeros and ones. -/
noncomputable def unweighted (a : α) : Matrix H H ℚ := .of fun u v => if (u, v) ∈ layer a then 1 else 0

/-- The numbers of paths to the `h` lanes are all zero if and only if the word is not live. -/
theorem after_unweighted_eq_zero (w : List α) : after 1 (unweighted layer) w = 0 ↔ (w.map layer).prod = ∅ := by
  refine ⟨fun zero => ?_, after_eq_zero_of_not_live id (by simp [unweighted])⟩
  have counts (w : List α) : ∀ v, 0 ≤ after 1 (unweighted layer) w v ∧
      ∀ u, (u, v) ∈ (w.map layer).prod → 0 < after 1 (unweighted layer) w v := by
    induction w using List.reverseRecOn with
    | nil => simp [after_nil]
    | append_singleton w a ih =>
      intro v
      have nonneg : ∀ x ∈ univ, 0 ≤ after 1 (unweighted layer) w x * unweighted layer a x v := fun x _ =>
        mul_nonneg (ih x).1 (by rw [unweighted, of_apply]; split <;> simp)
      rw [after_concat_apply]
      refine ⟨sum_nonneg nonneg, fun u huv => ?_⟩
      obtain ⟨x, hux, hxv⟩ : (u, v) ∈ (w.map layer).prod * layer a := by simpa using huv
      exact lt_of_lt_of_le (by simpa [unweighted, hxv] using (ih x).2 u hux) (single_le_sum nonneg (mem_univ x))
  ext ⟨u, v⟩
  simpa [zero] using (counts w v).2 u

/-! ## Random weights

The paper first lets the matrices depend on the place `i` in the word, and then removes the dependence. We work on
`n`-tuples of row vectors from the start, and begin with ones in every place. -/

variable {n : ℕ} [NeZero n]

open Classical in
/-- A letter multiplies the vector in the place `i` by its matrix with the weights `t (i, u, v)`, and moves it
cyclically to the place `i + 1`. -/
noncomputable def weighted (t : ZMod n × H × H → F) (a : α) : Matrix (ZMod n × H) (ZMod n × H) F :=
  .of fun x y => if y.1 = x.1 + 1 ∧ (x.2, y.2) ∈ layer a then t (x.1, x.2, y.2) else 0

/-- Each entry is a polynomial in the weights, of degree at most the length of the word. -/
theorem hasDegreeLE_after (w : List α) (y : ZMod n × H) :
    HasDegreeLE (fun t : ZMod n × H × H → F => after 1 (weighted layer t) w y) w.length := by
  induction w using List.reverseRecOn generalizing y with
  | nil => simpa only [after_nil] using HasDegreeLEIn.const _
  | append_singleton w a ih =>
    simp only [after_concat_apply, List.length_append, List.length_singleton]
    refine .sum fun x _ => (ih x).mul ?_
    by_cases h : y.1 = x.1 + 1 ∧ (x.2, y.2) ∈ layer a
    · exact (HasDegreeLEIn.coord (x.1, x.2, y.2)).congr fun t => (ite_eq_left h).symm
    · exact (HasDegreeLEIn.const 0).congr fun t => (ite_eq_right h).symm

/-- For a short live word one of these polynomials is not zero: choose a path, give the weight `1` to the edges that
start at its vertices, and give the weight `0` to the others. -/
theorem exists_weights_of_live {w : List α} (short : w.length ≤ n) (live : (w.map layer).prod ≠ ∅) :
    ∃ (y : ZMod n × H) (t : ZMod n × H × H → F), after 1 (weighted layer t) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := ne_empty_iff.1 live
  obtain ⟨p, -, path, -⟩ := (mem_prod_iff layer w).1 huv
  let t (e : ZMod n × H × H) : F := if e.2.1 = p e.1.val then 1 else 0
  have one (i : ℕ) (hi : i ≤ w.length) : after 1 (weighted layer t) (w.take i) (i, p i) = 1 := by
    induction i with
    | zero => rw [List.take_zero, after_nil, Pi.one_apply]
    | succ i ih =>
      have place : (i : ZMod n).val = i := ZMod.val_natCast_of_lt (by omega)
      have column (x : ZMod n × H) :
          weighted layer t w[i] x ((i + 1 : ℕ), p (i + 1)) = if x = (↑i, p i) then 1 else 0 := by
        have := path i hi
        simp only [weighted, of_apply, t, Nat.cast_succ, add_left_inj, Prod.ext_iff]
        grind
      rw [List.take_succ_eq_append_getElem hi, after_concat_apply]
      simp only [column]
      simpa using ih (Nat.le_of_succ_le hi)
  exact ⟨_, t, ne_of_eq_of_ne (by simpa only [List.take_length] using one _ le_rfl) one_ne_zero⟩

/-- The Schwartz–Zippel lemma with a union bound: over a large enough field, nonzero polynomials of low degree are all
nonzero at some common point. -/
theorem exists_forall_ne_zero [Fintype F] {β : Type} (s : Finset β) (f : β → (ι → F) → F) {d : ℕ}
    (degree : ∀ b ∈ s, HasDegreeLE (f b) d) (nonzero : ∀ b ∈ s, ∃ t, f b t ≠ 0) (large : #s * d < Fintype.card F) :
    ∃ t, ∀ b ∈ s, f b t ≠ 0 := by
  classical
  let bad := s.biUnion fun b => {t | f b t = 0}
  have rare : #bad * Fintype.card F < #(univ : Finset (ι → F)) * Fintype.card F :=
    calc _ ≤ ∑ b ∈ s, #{t | f b t = 0} * Fintype.card F := by
          rw [← sum_mul]; exact Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ b ∈ s, d * Fintype.card F ^ Fintype.card ι := sum_le_sum fun b hb =>
        (degree b hb).card_eq_mul_card_le (.const 0) (Function.ne_iff.2 (nonzero b hb))
      _ = Fintype.card F ^ Fintype.card ι * (#s * d) := by rw [sum_const, smul_eq_mul]; ring
      _ < _ := by
        rw [card_univ, Fintype.card_fun]
        exact Nat.mul_lt_mul_of_pos_left large (pow_pos Fintype.card_pos _)
  obtain ⟨t, -, good⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_right rare)
  exact ⟨t, by simpa [bad] using good⟩

/-- Over `q ≥ 2` letters there are fewer than `q ^ (n + 1)` words of length at most `n`. -/
theorem exists_finset_short_words [Fintype α] {q : ℕ} (hq : 2 ≤ q) (hα : Fintype.card α ≤ q) (n : ℕ) :
    ∃ W : Finset (List α), #W < q ^ (n + 1) ∧ ∀ w, w.length ≤ n → w ∈ W := by
  classical
  induction n with
  | zero => exact ⟨{[]}, by simp; omega, by simp⟩
  | succ n ih =>
    obtain ⟨W, few, all⟩ := ih
    refine ⟨insert [] ((univ ×ˢ W).image fun p => p.1 :: p.2), ?_, by rintro (_ | ⟨a, w⟩) <;> simp <;> exact all w⟩
    calc _ ≤ #(univ ×ˢ W : Finset (α × List α)) + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
      _ < q * (#W + 1) := by
        rw [card_product, card_univ, Nat.mul_succ]
        exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hα) hq
      _ ≤ _ := by rw [pow_succ' q (n + 1)]; exact Nat.mul_le_mul_left q few

/-- **Proposition 6.1,** for any alphabet of at most `2 ^ b` letters. The weights come from the field with `2 ^ k`
elements, where `k = (b + 1) n + b`. -/
theorem exists_matrices_for_short_words [Fintype α] [Nonempty H] {b : ℕ} (hb : 1 ≤ b) (hα : Fintype.card α ≤ 2 ^ b)
    (n : ℕ) [NeZero n] {d : ℕ} (hd : Fintype.card H * n * ((b + 1) * n + b) = d) :
    ∃ (ξ : Fin d → 𝔽₂) (T : α → Matrix (Fin d) (Fin d) 𝔽₂),
      ∀ w, w.length ≤ n → (after ξ T w = 0 ↔ (w.map layer).prod = ∅) := by
  classical
  let k := (b + 1) * n + b
  have hk : k ≠ 0 := by omega
  let K := GaloisField 2 k
  obtain ⟨W, few, all⟩ := exists_finset_short_words (Nat.pow_le_pow_right two_pos hb) hα n
  let lives := {w ∈ W | w.length ≤ n ∧ (w.map layer).prod ≠ ∅}
  have large : #lives * n < Fintype.card K :=
    calc _ < (2 ^ b) ^ (n + 1) * 2 ^ n := Nat.mul_lt_mul'' ((card_filter_le _ _).trans_lt few) Nat.lt_two_pow_self
      _ = _ := by rw [GaloisField.fintype_card 2 k hk]; simp only [k]; ring
  choose! entry nonzero using fun w (hw : w ∈ lives) =>
    exists_weights_of_live (F := K) layer (mem_filter.1 hw).2.1 (mem_filter.1 hw).2.2
  obtain ⟨t, good⟩ := exists_forall_ne_zero lives
    (fun w (t : ZMod n × H × H → K) => after 1 (weighted layer t) w (entry w))
    (fun w hw => (hasDegreeLE_after layer w _).mono (mem_filter.1 hw).2.1) nonzero large
  obtain ⟨ξ, T, same⟩ := exists_matrices_over_subfield 1 (weighted layer t) 𝔽₂ (d := d)
    (by rw [GaloisField.finrank 2 hk, Fintype.card_prod, ZMod.card, mul_comm n, hd])
  refine ⟨ξ, T, fun w short => (same w).trans ⟨fun zero => ?_, after_eq_zero_of_not_live Prod.snd ?_⟩⟩
  · exact by_contra fun live => good w (mem_filter.2 ⟨all w short, short, live⟩) (congrFun zero _)
  · exact fun a x y h => (ite_ne_right_iff.1 h).1.2

end TwoWayAutomata
