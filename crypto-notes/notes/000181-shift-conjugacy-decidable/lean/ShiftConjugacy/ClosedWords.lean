import ShiftConjugacy.Words
import ShiftConjugacy.CommonLimit.Walk.SingleLoops
import ShiftConjugacy.ClosedWords.Preserving
/-!
# Closed words act by conjugacies (Section 9)

Fix a frame W (I - W ≥ 0 has no cycle of length 0, and W and W⁻¹ are over 𝒪; see `NegativeCoefficients/SafeSteps`)
and a property Y that safe steps keep; it will be a value of the class χ. The closed words that keep Y form a group.
This group contains the small closed words, and the rotation of an orbit of each length that is present.

The first half of the file is about any group of closed words that contains the small ones. If it contains a rotation of
every length k ≥ 2, then it contains every closed word.

The words act on the satellites and on the left only. Frames take the place of the paper's admissible matrices.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter WordGroups
open Function (update)
noncomputable section
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι 𝒮} {i j : ι} {d : ℕ}

/-! ## Small loops and rotations generate the closed words -/

/-- A group of closed words that contains all those of small weight. -/
structure ContainsSmallLoops (K : Matrix ι ι 𝒮 → Prop) : Prop extends WordGroup K where
  closed : ∀ {P}, K P → Closed P
  small : ∀ᶠ P in light, Closed P → K P

/-- The group contains the rotation γ_d, at some pair of places. -/
def Rotates (K : Matrix ι ι 𝒮 → Prop) (d : ℕ) : Prop := ∃ i j, i ≠ j ∧ K (rotation i j d)

namespace ContainsSmallLoops
variable {K : Matrix ι ι 𝒮 → Prop} (hK : ContainsSmallLoops K)
include hK

theorem null (h : NullWord P) : K P :=
  let ⟨_, hε, small⟩ := hK.small; small P (null_weight h hε.le) ⟨inEL_of h, null_lim h⟩

variable [ThreeIndices ι]

/-- **The group is normal in EL** (Lemma 9.3), although a conjugating word may lead far away. It contains EL(𝔭), and
closed words are central modulo EL(𝔭). -/
theorem normal : NormalWordGroup K := ⟨hK.toWordGroup, fun {P Q} hP hQ => by
  obtain ⟨G, _, φ, hφ, ker⟩ := (null_words_normal (ι := ι)).exists_quotient
  have word := hK.word hQ
  have kills : Kills φ (𝒮.lim · = 0) := fun i j a hij ha => (ker (inEL_letter hij)).2 (.letter hij ha)
  have central : Commute (φ Q) (φ P) := hφ.central 𝒮.lim kills word (hK.closed hQ).lim hP
  have commutator : NullWord (P * Q * P⁻¹ * Q⁻¹) := (ker (by in_EL)).1 (by
    rw [hφ.mul (by in_EL) word.inv, hφ.conj hP word, hφ.inv word, ← central.eq]; simp)
  simpa only [nonsing_inv_mul_cancel_right _ _ word.unit] using hK.mul (hK.null commutator) hQ⟩

/-- The conjugations can be removed, at the cost of half the degree. Modulo the group, an element of EL(t^(2l)) is a
word in letters divisible by t^l. -/
theorem remove_conjugations {G : Type} [Group G] {φ : Matrix ι ι 𝒮 → G} (hφ : WordHom φ) (kills : ∀ {P}, K P → φ P = 1)
    {k l : ℕ} (half : l + l ≤ k) (deep : JoinEL K (tIdeal k) P) : ∃ L, WordWith (· ∈ tIdeal l) L ∧ φ P = φ L := by
  have words := hK.normal.joinEL (tIdeal k)
  induction deep with
  | base h => exact ⟨1, .one, by rw [hφ.one, kills h]⟩
  | mul hP hQ ih ih' =>
    obtain ⟨L, hL, e⟩ := ih
    obtain ⟨L', hL', e'⟩ := ih'
    exact ⟨_, hL.mul hL', by rw [hφ.mul (words.word hP) (words.word hQ), e, e', hφ.mul (inEL_of hL) (inEL_of hL')]⟩
  | @conj P i j a hP hij ha =>
    obtain ⟨x, hx⟩ := 𝒮.exists_cofactor ((pow_dvd_pow X half).trans (mem_tIdeal.1 ha))
    have same : φ (𝐞 i j a) = φ (𝐞 i j (𝒮.t ^ l * (x * 𝒮.t ^ l))) :=
      hφ.congr (p := (𝒮.lim · = 0)) (fun i j a hij ha => kills (hK.null (.letter hij ha))) hij
        (by simp only [map_sub, map_mul, map_pow, hx, 𝒮.lim_t]; ring)
    refine ⟨_, suslin hP.mul_inv hij (t_pow_mem_tIdeal l) (Ideal.mul_mem_left _ x (t_pow_mem_tIdeal l)), ?_⟩
    rw [hφ.conj hP (inEL_letter hij), hφ.conj hP (inEL_letter hij), same]

variable [Nonempty ι]

/-- **The group contains the closed words of every high level** (Lemma 9.3), because they can be rounded. -/
theorem high_level : ∀ᶠ k in atTop, ∀ P, JoinEL K (tIdeal k) P → Closed P → K P := by
  obtain ⟨ε, hε, small⟩ := hK.small
  obtain ⟨l, filled⟩ := loops_can_be_filled (ι := ι) hε
  refine eventually_atTop.2 ⟨l + l, fun k hk P deep hP => ?_⟩
  obtain ⟨G, _, φ, hφ, ker⟩ := hK.normal.exists_quotient
  obtain ⟨L, long, same⟩ := hK.remove_conjugations hφ (fun h => (ker (hK.word h)).2 h) hk deep
  have limits : P.map 𝒮.lim = L.map 𝒮.lim :=
    hφ.map_eq (fun P hP h => (hK.closed ((ker hP).1 h)).lim) hP.word (inEL_of long) same
  rw [← ker hP.word, same]
  exact filled hφ (fun P light closed => (ker closed.word).2 (small P light closed)) long
    ⟨inEL_of long, limits.symm.trans hP.lim⟩

/-- **Proposition 9.6.** With the rotations of all lengths greater than `k`, the group contains the closed words of
level `k`. The degrees are cleared one by one until rounding takes over. -/
theorem level {k : ℕ} (hk : 1 ≤ k) (rotates : ∀ d, k < d → Rotates K d) (deep : JoinEL K (tIdeal k) P)
    (hP : Closed P) : K P := by
  have deeper : ∀ n, k ≤ n → JoinEL K (tIdeal n) P := Nat.le_induction deep fun n hn ih =>
    let ⟨_, _, hij, h⟩ := rotates (n + 1) (by omega)
    level_with_trivial_rotation hK.normal hK.closed (by omega) hij h ih hP
  obtain ⟨n, hn, high⟩ := ((eventually_ge_atTop k).and hK.high_level).exists
  exact high P (deeper n hn) hP

/-- **With a rotation of every length, the group contains every closed word.** -/
theorem all_closed (rotates : ∀ d, 2 ≤ d → Rotates K d) (hP : Closed P) : K P :=
  hK.level le_rfl rotates (closed_mem_first_level hK.normal hP) hP

/-- **A full turn is trivial**, given the rotations of greater lengths. So a missing rotation leaves only a residue
modulo its length. -/
theorem full_turn (hij : i ≠ j) (hd : 1 ≤ d) (rotates : ∀ n, d < n → Rotates K n) : K (rotation i j d ^ d) := by
  have closed := closed_rotation hij hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨G, _, φ, hφ, ker⟩ := (hK.normal.joinEL (tIdeal (k + 1))).exists_quotient
  have kills : Kills φ (𝒮.mod (k + 1) · = 0) := fun i j a hij ha =>
    (ker (inEL_letter hij)).2 (.letter hij (mem_tIdeal.2 (𝒮.mod_eq_zero.1 ha)))
  refine hK.level hd rotates ((ker (closed.pow _).word).1 ?_) (closed.pow _)
  rw [hφ.pow closed.word, rotation_eq_symbol hφ kills hij]
  exact hφ.symbol_pow kills hij (𝒮.mod_eq_zero.2 (by simp))

end ContainsSmallLoops

/-! ## The closed words that keep Y

The paper's group 𝒦_left is `Preserves Y W W W`. -/

/-- A word whose limit fixes a frame is closed, because a frame is invertible. -/
theorem Frame.closed_of_fixes {W : SeriesMatrix ι} (hW : Frame W) (hP : InEL P) (fixes : P.map 𝒮.lim * W = W) :
    Closed P :=
  ⟨hP, by rw [← mul_nonsing_inv_cancel_right W (P.map 𝒮.lim) hW.acyclic.unit, fixes, hW.acyclic.mul_inv]⟩

open Walks
variable {W U : SeriesMatrix ι} {c : ℝ} {Y : SeriesMatrix ι → SeriesMatrix ι → Prop} {x : ι → Series}
  (hY : KeptBySafeSteps c W Y) (hW : Frame W) (hc : 0 < c)
include hY hW hc

/-- **Small closed words keep Y**, because they stay near W. -/
theorem small_loops_preserve : ContainsSmallLoops (Preserves Y W W W) where
  word := Preserves.word
  one := .one
  mul := Preserves.mul
  inv := Preserves.inv
  closed h := hW.closed_of_fixes h.word h.eq
  small := by
    obtain ⟨ε, hε, safe⟩ := small_words_safe hW hc
    have light (P : Matrix ι ι 𝒮) (w) (h : WeightLE P w) (hw : w ≤ ε) : Preserves Y W W (P.map 𝒮.lim * W) P := by
      induction h with
      | one _ => rw [map_one_matrix, one_mul]; exact .one
      | @step i j a P u v w hij ha hP sum ih =>
        have before : v ≤ ε := by linarith [ha.nonneg]
        have letter : u ≤ ε := by linarith [hP.nonneg]
        refine (safe_letter_preserves hY hW ⟨hij, by rw [Matrix.map_mul, letter_map, mul_assoc], ?_⟩).mul (ih before)
        exact safe _ _ _ (hP.mono before) (hP.step hij ha (sum.trans hw)) (ha.mono letter)
    exact ⟨ε, hε, fun P h closed => by simpa only [closed.lim, one_mul] using light P ε h le_rfl⟩

/-- The word w_ij(a, b) carries a loop t^d = ab to an isolated vertex through the five frames (9.6), so it keeps Y. -/
theorem transfer_preserves {a b : 𝒮} {p n : ℕ} (ha : 𝒮.lim a = X ^ p) (hb : 𝒮.lim b = X ^ n) (hn : 1 ≤ n)
    (hd : p + n = d) (hx : ∀ k, Loop (x k)) (hij : i ≠ j) (hi : x i = X ^ d) (hj : x j = 0) :
    Preserves Y W (diagonalGraph x) (diagonalGraph (x ∘ Equiv.swap i j)) (transfer i j a b (𝒮.star d)) := by
  obtain ⟨_, _, _, step₁, step₂, step₃, step₄⟩ := five_matrices hc hx hij hj (X_pow_nonneg p) (pos_X_pow hn) pos_zero
    (pow_mem X_mem_𝒪 p) (pow_mem X_mem_𝒪 n) (by rw [hi, zero_add, ← pow_add, hd])
  have swapped : update (update x i 0) j (X ^ d) = x ∘ Equiv.swap i j := funext fun k => by
    simp only [Function.update_apply, Function.comp, Equiv.swap_apply_def]; grind
  simp only [remainder, hi, sub_zero, geomSeries_zero, mul_one, swapped] at step₁ step₃ step₄
  rw [← 𝒮.lim_star (d := d) (by omega)] at step₁ step₄
  simp only [← ha, ← hb, ← map_mul, ← map_neg] at step₁ step₂ step₃ step₄
  exact (((safe_letter_preserves hY hW step₄).mul (safe_letter_preserves hY hW step₃)).mul
    (safe_letter_preserves hY hW step₂)).mul (safe_letter_preserves hY hW step₁)

theorem carry_preserves (hd : 1 ≤ d) (hx : ∀ k, Loop (x k)) (hij : i ≠ j) (hi : x i = X ^ d) (hj : x j = 0) :
    Preserves Y W (diagonalGraph x) (diagonalGraph (x ∘ Equiv.swap i j)) (carry i j d) :=
  transfer_preserves hY hW hc (p := 0) (by simp) (by simp) hd (zero_add d) hx hij hi hj

variable [ThreeIndices ι]

/-- A loop may be based at any frame that safe steps reach, because the group is normal. -/
theorem preserves_of_walk (walk : SafeWalk c W U) (h : Preserves Y W U U P) : Preserves Y W W W P := by
  obtain ⟨T, hT⟩ := safe_walk_lifts hY hW walk
  have := (small_loops_preserve hY hW hc).normal.conj hT.word (hT.inv.mul (h.mul hT))
  rwa [mul_nonsing_inv_cancel_left _ _ hT.word.unit, mul_nonsing_inv_cancel_right _ _ hT.word.unit] at this

/-- **Rotating an orbit keeps Y** (Lemma 9.5). -/
theorem rotation_preserves (hd : 2 ≤ d) (h : HasOrbit c W d) : Rotates (Preserves Y W W W) d := by
  obtain ⟨x, i, j, walk, hx, hij, hi, hj⟩ := h
  exact ⟨i, j, hij, preserves_of_walk hY hW hc walk ((carry_preserves hY hW hc (by omega) hx hij hi hj).inv.mul
    (transfer_preserves hY hW hc (p := 1) (n := d - 1) (by simp) (by simp) (by omega) (by omega) hx hij hi hj))⟩

/-- **Exchanging two orbits of the same length keeps Y.** -/
theorem exchange_preserves (hd : 1 ≤ d) (h : HasTwoOrbits c W d) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ Preserves Y W W W (exchange i j l d) := by
  obtain ⟨x, i, j, l, walk, hx, hij, hil, hjl, hi, hj, hl⟩ := h
  have first := carry_preserves hY hW hc hd hx hil hi hl
  have second := carry_preserves (x := x ∘ Equiv.swap i l) hY hW hc hd (fun _ => hx _) hij.symm
    (by simp [Equiv.swap_apply_def, hij.symm, hjl, hj]) (by simpa using hl)
  have third := carry_preserves (x := (x ∘ Equiv.swap i l) ∘ Equiv.swap j i) hY hW hc hd (fun _ => hx _) hjl.symm
    (by simp [Equiv.swap_apply_def, hil.symm, hjl.symm, hi]) (by simpa using hl)
  rw [show ((x ∘ Equiv.swap i l) ∘ Equiv.swap j i) ∘ Equiv.swap l j = x from funext fun k => by
    simp only [Function.comp, Equiv.swap_apply_def]; grind] at third
  exact ⟨i, j, l, hij, hil, hjl, preserves_of_walk hY hW hc walk ((third.mul second).mul first)⟩

end
end ShiftConjugacy
