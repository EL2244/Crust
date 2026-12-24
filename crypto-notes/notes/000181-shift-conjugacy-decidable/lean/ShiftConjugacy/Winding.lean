import ShiftConjugacy.Winding.Transfer
import ShiftConjugacy.Winding.UnitEdges
/-!
# The residues of a word (Sections 12.1 and 12.2)

A word that is congruent to I modulo a high power of t changes only long edges, yet it may wind around the missing
periods. This file reads off its residues. They are the same for every graph that the word acts on, they add under
products, and they vanish on letters. The rotation of an orbit of length d has residue 1 modulo d and no other, and the
exchange of two such orbits has the half turns of Lemma 12.4.

In particular the rotations are independent, and the one of length d has order at least d, as in the proof of
Proposition 12.6.

1. A polynomial matrix becomes an integer matrix by way of its companion matrix, and a word becomes an equivalence by
   way of its Toeplitz matrix (`Companion`). So it has residues in the sense of `Obstruction` (`Multiplication`). The
   partial products of a word may have negative coefficients, which the residues do not mind.
2. Residues see only short cycles (`Locality`, `Triangular`). So those of a word that is congruent to I do not depend on
   the graph (`Words`).
3. On a graph of disjoint loops they can be counted by hand (`Cycles`, `Loops`, `Transfer`).
-/
namespace ShiftConjugacy
open PowerSeries Matrix Companion SignGyration
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N P P' : SeriesMatrix ι} {k q d : ℕ} {i j l : ι} {x v : Series}

/-- The residues of the passage from the graph with no edges to the signed graph with presentation P. -/
noncomputable def winding (P : SeriesMatrix ι) : ∀ k, ZMod k := -turn P 1

theorem CongruentWord.agree (h : CongruentWord q P) (hq : k + 2 ≤ q) : Agree (k + 2) P 1 :=
  fun i j => (pow_dvd_pow X hq).trans (h.dvd i j)

/-- **The residues of a word are those of its action on any graph.** The equivalence R matches the vertices of N with
those of P N. -/
theorem residue_eq_winding (hN : Plain N) (hN' : Plain (P * N)) (hP : CongruentWord q P) :
    ∃ (n n' : ℕ) (L : Matrix (Fin n) (Fin n) ℤ) (L' : Matrix (Fin n') (Fin n') ℤ) (Z : Matrix ι (Fin n) ℤ)
      (R : Matrix (Fin n) (Fin n') ℤ), Linearization N L Z ∧ Linearization (P * N) L' (Z * R) ∧ IsEquivalence L L' R ∧
      ∀ k, k + 2 ≤ q → residue L L' R k = winding P k := by
  have normal := normal_of_plain hN
  have const : atZero P = 1 := by simpa [normal.const] using (normal_of_plain hN').const
  have const' : atZero P⁻¹ = 1 := by simpa [const] using congrArg atZero hP.word.mul_inv
  have there : act P N = P * N := by rw [act, const', mul_one]
  have back := multiplies_turn hP.word.inv (normal.act hP.word)
  have cancel := turn_mul hP.word.inv hP.word normal
  rw [← act_mul, hP.word.inv_mul, act_one, there] at back
  rw [hP.word.inv_mul, turn_one normal, there] at cancel
  obtain ⟨n, n', L, L', Z, R, hL, hL', hR, e⟩ := back.exists_linearizations hN hN' const'
  refine ⟨n, n', L, L', Z, R, hL, hL', hR, fun k hk => ?_⟩
  rw [e, eq_neg_of_add_eq_zero_left cancel.symm]
  exact congrArg Neg.neg (turn_of_congruent hP.word (hP.agree hk) normal)

/-- **They add under products.** -/
theorem winding_mul (hP : CongruentWord q P) (hP' : Word polys P') (hq : k + 2 ≤ q) :
    winding (P * P') k = winding P k + winding P' k := by
  simp only [winding, turn_mul hP.word hP' .one, Pi.neg_apply, Pi.add_apply, neg_add,
    turn_of_congruent hP.word (hP.agree hq) (Normal.one.act hP')]

/-- **A letter has none.** -/
theorem winding_letter (ne : i ≠ j) (hx : x ∈ polys) : winding (𝐞 i j x) = 0 :=
  neg_eq_zero.2 <| Carries.turn_letter (p := .subtype (· ≠ i))
    ⟨.one, fun x y => by simp [Matrix.one_apply, Subtype.val_inj], fun _ _ _ => rfl⟩
      .one (fun ⟨y, e⟩ => y.2 e) ⟨⟨j, ne.symm⟩, rfl⟩ hx

/-! ## Rotations and exchanges -/

/-- The residues of a round trip can be read off the loops that it carries. -/
theorem winding_of_round_trip {σ : Type} [Fintype σ] {p : σ ↪ ι} {z : ZMod k}
    (h : Leads k P (placed d p) (placed d p) z)
    (const : atZero P = 1) (inverse : X ^ (k + 2) ∣ (1 - X ^ d) * v - 1) : winding P k = -z := by
  rw [← h.residue, turn_of_congruent h.word (fun i j => ?_) h.normal]; rfl
  have := h.agree.mul 1 (atZero P) i j
  rw [one_mul, ← mul_eq_act h.word, const, mul_one, ← sub_mul, placed, mul_diagonal] at this
  split_ifs at this
  · convert dvd_sub (this.mul_right v) (inverse.mul_left ((P - 1) i j)) using 1; ring
  · rwa [mul_one] at this

theorem atZero_transfer (ne : i ≠ j) (hb : d ≠ 0) (hv : constantCoeff v = 1) :
    atZero (transfer i j x (X ^ d) v) = 1 := by
  simp [transfer, atZero_letter, hb, hv, transvection_mul_transvection_same _ _ ne]

/-- **The rotation of an orbit of length d has residue 1 modulo d, and no other.** It carries the loop over as
t · t^(d-1) and back as 1 · t^d. Here v is 1 / (1 - t^d), cut off. -/
theorem winding_rotation (ne : i ≠ j) (hd : 2 ≤ d) (hv : v ∈ polys)
    (inverse : X ^ q ∣ (1 - X ^ d) * v - 1) (hq : k + 2 ≤ q) :
    winding ((transfer i j 1 (X ^ d) v)⁻¹ * transfer i j X (X ^ (d - 1)) v) k = if k = d then 1 else 0 := by
  have : NeZero d := ⟨by omega⟩
  have inverse := (pow_dvd_pow X hq).trans inverse
  have hv₀ : constantCoeff v = 1 := by simpa [NeZero.ne d, sub_eq_zero] using map_dvd constantCoeff inverse
  let place (i : ι) : Unit ↪ ι := ⟨fun _ => i, fun _ _ _ => rfl⟩
  have moved : Relocates (place i) (place j) i j := ⟨⟨(), rfl⟩, fun ⟨_, e⟩ => ne e, fun _ => (ite_eq_left rfl).symm⟩
  have carry (a b) (sum : a + b = d) (pos : b ≠ 0) := moved.leads_transfer sum pos (fun _ => .inl rfl) hv inverse
  -- On the round trip the changes of numbering cancel, and d - 1 shifts are undone against d.
  have trip := (carry 1 (d - 1) (by omega) (by omega)).trans
    ((carry 0 d (by omega) (by omega)).symm (carries_placed d _).toNormal)
  rw [pow_zero, pow_one] at trip
  rw [winding_of_round_trip trip _ inverse]
  · simp only [shiftResidue, nsmul_eq_mul, Nat.cast_pred (NeZero.pos d), Fintype.card_unit]
    split_ifs <;> push_cast <;> ring
  · simpa [atZero_transfer ne _ hv₀, NeZero.ne d, show d - 1 ≠ 0 by omega]
      using congrArg atZero (carry 0 d (by omega) (by omega)).word.inv_mul

/-- **Lemma 12.4. The exchange of two orbits of length d is half a turn modulo 2d, 4d, 8d, ….** The loops at i and j
change places by way of the spare vertex l. -/
theorem winding_exchange (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (hd : 1 ≤ d) (hv : v ∈ polys)
    (inverse : X ^ q ∣ (1 - X ^ d) * v - 1) (hq : k + 2 ≤ q) :
    winding (transfer l j 1 (X ^ d) v * transfer j i 1 (X ^ d) v * transfer i l 1 (X ^ d) v) k = halfTurns d k := by
  have : NeZero d := ⟨by omega⟩
  have inverse := (pow_dvd_pow X hq).trans inverse
  have hv₀ : constantCoeff v = 1 := by simpa [NeZero.ne d, sub_eq_zero] using map_dvd constantCoeff inverse
  have pair {i j : ι} (ne : i ≠ j) : ∃ p : Fin 2 ↪ ι, p 0 = i ∧ p 1 = j :=
    ⟨⟨![i, j], by simp [Function.Injective, Fin.forall_fin_two, ne, ne.symm]⟩, rfl, rfl⟩
  obtain ⟨p₀, h₀⟩ := pair ij
  obtain ⟨p₁, h₁⟩ := pair jl.symm
  obtain ⟨p₂, h₂⟩ := pair il.symm
  obtain ⟨p₃, h₃⟩ := pair ij.symm
  have carry (p p' : Fin 2 ↪ ι) (i j)
      (h : i ∈ Set.range p ∧ j ∉ Set.range p ∧ ∀ x, p' x = if p x = i then j else p x) :=
    Relocates.leads_transfer ⟨h.1, h.2.1, h.2.2⟩ (zero_add d) (NeZero.ne d) (fun _ => .inr rfl) hv inverse
  -- Each leg is a full turn of both loops, which has no residue. What is left is that the loops have traded numbers.
  have trip := ((carry p₀ p₁ i l ?_).trans (carry p₁ p₂ j i ?_)).trans (carry p₂ p₃ l j ?_)
  · have same : placed d p₃ = placed d p₀ := by simp only [placed, Set.mem_range, Fin.exists_fin_two, h₀, h₃, or_comm]
    have swapped : offset d p₃ = halfTurns d + offset d p₀ := (multiplies_offset d p₃).unique (by
      convert (multiplies_offset d p₀).trans multiplies_swap using 1
      rw [inclusion_mul]
      exact congrArg inclusion (funext (by simp [Fin.forall_fin_two, h₀, h₃])))
    rw [same, pow_zero, ← mul_assoc] at trip
    have full : d • shiftResidue d (Fintype.card (Fin 2)) k = 0 := by
      rw [shiftResidue, nsmul_eq_mul]; split_ifs with e
      exacts [by simp [← e], mul_zero _]
    rw [winding_of_round_trip trip (by simp [atZero_transfer _ (NeZero.ne d) hv₀, il, ij.symm, jl.symm]) inverse,
      swapped, full]
    simp
  all_goals simp [Fin.forall_fin_two, Fin.exists_fin_two, h₀, h₁, h₂, h₃, ij, il, jl, ij.symm, il.symm, jl.symm]

end ShiftConjugacy
