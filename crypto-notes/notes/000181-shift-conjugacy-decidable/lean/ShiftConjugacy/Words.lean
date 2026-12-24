import ShiftConjugacy.Words.RelativeGroups.OneLevel
import ShiftConjugacy.Words.Rounding.Grid
/-!
# Words in elementary matrices (Section 7)

This is the algebra and the topology of the proof, and it deals only with matrices. A closed word can be cleared out of
each low degree at the cost of one commutator κ, which is the rotation of an orbit. In high degrees it can be cut into
small closed words.

* `Words/Sequences`: a convergent sequence of polynomial matrices is one matrix over a ring 𝒮. The ideal 𝔭 of sequences
  with limit 0 is its own square (`null_is_product`).
* `Words/Weights`, `Words/Rotations`: words of small weight, `Closed` words, `rotation` and `exchange`.
* `Words/RelativeGroups/`: the groups EL(𝔞) over any commutative ring. Lemma 7.1 is `suslin` and `WordHom.central`.
  `JoinEL K 𝔞` is the group K · EL(𝔞), and we work modulo a normal subgroup through a homomorphism φ that kills it.
* `Words/Rounding/`: Lemma 7.3 (`small_word`), the contraction t ↦ θt, rounding (`exists_rounding`), and the grid.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter WordGroups
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι 𝒮}

/-! ## Letters that tend to I -/

/-- Words in letters with limit 0. -/
abbrev NullWord (P : Matrix ι ι 𝒮) : Prop := WordWith (𝒮.lim · = 0) P

theorem null_lim (h : NullWord P) : P.map 𝒮.lim = 1 := by
  induction h with
  | one => exact map_one_matrix _
  | step _ ha _ ih => rw [Matrix.map_mul, letter_map, ha, ih, transvection_zero, mul_one]

/-- By 𝔭 = 𝔭² and Lemma 7.1(a), these words form a normal subgroup, which is therefore EL(𝔭). -/
theorem null_words_normal [ThreeIndices ι] : NormalWordGroup (NullWord (ι := ι)) where
  word := inEL_of
  one := .one
  mul := WordWith.mul
  inv h := h.inv' fun a ha => by rw [map_neg, ha, neg_zero]
  conj hP hQ := by
    induction hQ with
    | one => rw [mul_one, hP.mul_inv]; exact .one
    | step hij ha _ ih =>
      obtain ⟨x, y, hx, hy, rfl⟩ := null_is_product ha
      rw [conj_mul hP]
      exact ((suslin hP.mul_inv hij (RingHom.mem_ker.2 hx) (RingHom.mem_ker.2 hy)).mono
        fun _ => RingHom.mem_ker.1).mul ih

theorem null_weight {w : ℝ} (h : NullWord P) (hw : 0 ≤ w) : WeightLE P w := by
  induction h with
  | one => exact .one hw
  | step hij ha _ ih => exact ih.step hij (by rw [ha]; exact normLE_zero le_rfl) (zero_add w).le

/-! ## Clearing one degree at a time -/

section
variable [ThreeIndices ι] {K : Matrix ι ι 𝒮 → Prop} {i j i₀ j₀ : ι} {k : ℕ} {a b : 𝒮}

/-- A closed word lies in EL(t), because modulo EL(t) every word equals its constant term. -/
theorem closed_mem_first_level (hK : NormalWordGroup K) (hP : Closed P) : JoinEL K (tIdeal 1) P := by
  obtain ⟨G, _, φ, hφ, ker⟩ := (hK.joinEL (tIdeal 1)).exists_quotient
  let const : Series →+* 𝒮 := (Int.castRingHom 𝒮).comp constantCoeff
  have kills : Kills φ (· ∈ tIdeal 1) := fun i j a hij ha => (ker (inEL_letter hij)).2 (.letter hij ha)
  have same : φ P = φ ((P.map 𝒮.lim).map const) :=
    hφ.map_congr kills (RingHom.id 𝒮) (const.comp 𝒮.lim) sub_const_mem_tIdeal hP.word
  rw [← ker hP.word, same, hP.lim, map_one_matrix, hφ.one]

/-- Modulo EL(t^(k+1)) the rotation γ_(k+1) is the commutator of e_ij(t) and e_ji(t^k). So if it is trivial, all letters
e_ij(tx) and e_ji(t^k y) commute. -/
theorem opposite_letters_commute {G : Type} [Group G] {φ : Matrix ι ι 𝒮 → G} (hφ : WordHom φ)
    (kills : Kills φ (𝒮.mod (k + 1) · = 0)) (ne : i₀ ≠ j₀) (turn : φ (rotation i₀ j₀ (k + 1)) = 1)
    (hij : i ≠ j) (ha : a ∈ tIdeal 1) (hb : b ∈ tIdeal k) : Commute (φ (𝐞 i j a)) (φ (𝐞 j i b)) := by
  have one_pair := commutatorElement_eq_one_iff_commute.1 ((rotation_eq_symbol hφ kills ne).symm.trans turn)
  obtain ⟨x, hx⟩ := 𝒮.exists_cofactor (mem_tIdeal.1 ha)
  obtain ⟨y, hy⟩ := 𝒮.exists_cofactor (mem_tIdeal.1 hb)
  rw [hφ.congr (a := a) (b := 𝒮.t * x) kills hij (𝒮.mod_eq_zero.2 (by simp [hx])),
    hφ.congr (a := b) (b := 𝒮.t ^ k * y) kills hij.symm (𝒮.mod_eq_zero.2 (by simp [hy]))]
  refine hφ.commute_multiples kills ?_ (fun c => ⟨constantCoeff (𝒮.lim c), ?_⟩) ne one_pair hij
  · exact 𝒮.mod_mul_eq_zero (by simpa using t_pow_mem_tIdeal 1) (t_pow_mem_tIdeal k)
  · rw [← sub_mul]; exact 𝒮.mod_mul_eq_zero (sub_const_mem_tIdeal c) (t_pow_mem_tIdeal k)

/-- **Lemma 7.2: only the rotation stands between one level and the next.** Let K be a normal subgroup of closed words
that contains γ_(k+1). Then a closed word in K · EL(t^k) lies in K · EL(t^(k+1)). -/
theorem level_with_trivial_rotation (hK : NormalWordGroup K) (closed : ∀ {P}, K P → Closed P) (hk : 1 ≤ k) (ne : i ≠ j)
    (rotates : K (rotation i j (k + 1))) (deep : JoinEL K (tIdeal k) P) (hP : Closed P) :
    JoinEL K (tIdeal (k + 1)) P := by
  have : Nonempty ι := ⟨i⟩
  -- Work modulo K · EL(t^(k+1)), where opposite letters commute.
  obtain ⟨G, _, φ, hφ, ker⟩ := (hK.joinEL (tIdeal (k + 1))).exists_quotient
  have killsK (P) (h : K P) : InEL P ∧ φ P = 1 := ⟨hK.word h, (ker (hK.word h)).2 (.base h)⟩
  have kills : Kills φ (𝒮.mod (k + 1) · = 0) := fun i j a hij ha =>
    (ker (inEL_letter hij)).2 (.letter hij (mem_tIdeal.2 (𝒮.mod_eq_zero.1 ha)))
  have layer : Layer φ (𝒮.mod (k + 1)) (tIdeal 1) (tIdeal k) :=
    { toWordHom := hφ
      kills := kills
      ker := fun P hP h =>
        ((ker hP).1 h).map_eq (fun P h => (closed h).map_mod _) fun a ha => 𝒮.mod_eq_zero.2 (mem_tIdeal.1 ha)
      le := fun h => mem_tIdeal.2 ((pow_dvd_pow X hk).trans (mem_tIdeal.1 h))
      mul_vanishes := 𝒮.mod_mul_eq_zero
      exists_int := fun c => ⟨_, sub_const_mem_tIdeal c⟩
      opposite := opposite_letters_commute hφ kills ne (killsK _ rotates).2 }
  -- There an element of EL(t^k) is determined by its matrix modulo t^(k+1), and that of a closed word is I.
  exact (ker hP.word).1 (layer.eq_one_of_congruent killsK deep (hP.map_mod _))

end

/-! ## Filling a loop by rounding -/

open Rounding Topology in
/-- **Proposition 7.4: a closed word in long enough letters is a product of conjugates of small closed words.** That is,
a homomorphism that kills the small ones kills it. -/
theorem loops_can_be_filled [Nonempty ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, ∀ {G : Type} [Group G] {φ : Matrix ι ι 𝒮 → G}, WordHom φ → (∀ P, WeightLE P ε → Closed P → φ P = 1) →
      ∀ {P}, WordWith (· ∈ tIdeal l) P → Closed P → φ P = 1 := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  obtain ⟨m, l, labelled⟩ := exists_labelling o hε
  refine ⟨l, fun hφ kills P long closed => ?_⟩
  obtain ⟨label, labelling⟩ := labelled hφ kills
  obtain ⟨row, rows, top⟩ := labelling.exists_rows hφ (cut_word long)
  -- The word is closed, so every row of the grid ends at I, and nearby rows have the same product.
  have constant (θ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : ∀ᶠ θ' in 𝓝[Set.Icc 0 1] θ, row θ' = row θ := by
    simpa only [closed.lim, map_one_matrix, labelling.self .one, one_mul] using rows.next θ hθ
  rw [← top, ← rows.bottom]
  exact isPreconnected_Icc.induction₂ (fun θ θ' => row θ' = row θ) constant (by grind) (by grind) (by simp) (by simp)

end ShiftConjugacy
