import ShamirLeakage.Background.Spectrum
import ShamirLeakage.Inverse.Directions
import ShamirLeakage.Relations.SmallModulus

/-!
# Each party's phase depends only on its own entry of the direction (Lemma 16.6)

Suppose that the derivatives have a large relation in many directions. The modulus comes from a small set and the phases
from short lists, so by the pigeonhole principle we can fix the modulus, and the position of each phase in its list.
-/

noncomputable section

namespace ShamirLeakage.Inverse

open Finset Polynomial ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {Z : (ZMod p)[X]} {d k C : ℕ} {ψ : ZMod p → ZMod p → ℂ}
  {G : (ZMod p)[X] → Prop}

/-- If `x h z` lies in a short list that depends only on `z` and `h(z)`, then for many `h` it is a function of them. -/
theorem exists_local_choice {μ : Law (ZMod p)[X]} {J : Finset (ZMod p)} {L : ZMod p → ZMod p → Finset (ZMod p)[X]}
    {x : (ZMod p)[X] → ZMod p → (ZMod p)[X]} {ℓ : ℕ} {δ : ℝ} (short : ∀ z y, #(L z y) ≤ ℓ)
    (listed : ∀ h, G h → ∀ z ∈ J, x h z ∈ L z (h.eval z)) (pos : 0 < μ.pr G) (dense : ℓ ^ #J * δ ≤ μ.pr G) :
    ∃ W : ZMod p → ZMod p → (ZMod p)[X], δ ≤ μ.pr fun h => G h ∧ ∀ z ∈ J, x h z = W z (h.eval z) := by
  let W (i : J → Fin ℓ) (z y : ZMod p) := if hz : z ∈ J then (L z y).toList.getD (i ⟨z, hz⟩) 0 else 0
  have cover (h) (hh : G h) : ∃ i, ∀ z ∈ J, x h z = W i z (h.eval z) := by
    choose i lt entry using fun z : J => List.getElem_of_mem (mem_toList.2 (listed h hh z z.2))
    refine ⟨fun z => ⟨i z, (lt z).trans_le (by simpa using short _ _)⟩, fun z hz => ?_⟩
    simp only [W, dite_eq_left hz, List.getD_eq_getElem _ _ (lt ⟨z, hz⟩)]
    exact (entry ⟨z, hz⟩).symm
  obtain ⟨i, -, likely⟩ := exists_likely_of_cover (s := univ) (δ := δ)
    (F := fun i h => G h ∧ ∀ z ∈ J, x h z = W i z (h.eval z))
    (fun h _ hh => (cover h hh).imp fun i hi => ⟨mem_univ i, hh, hi⟩) pos (by simpa using dense)
  exact ⟨W i, likely⟩

/-- For the directions `h` in `G`, the phases `W z (h(z))` form a relation with modulus `Q`, and away from its roots the
derivatives have correlation at least `2 ^ (-A)` with them. -/
structure IsLocal (I : Finset (ZMod p)) (Z : (ZMod p)[X]) (d k A : ℕ) (ψ : ZMod p → ZMod p → ℂ) (G : (ZMod p)[X] → Prop)
    (Q : (ZMod p)[X]) (W : ZMod p → ZMod p → (ZMod p)[X]) : Prop where
  direction : ∀ h, G h → h ∈ (directions Z k).support
  ne_zero : Q ≠ 0
  natDegree_le : Q.natDegree ≤ 2 * spare d k
  orthogonal : ∀ h, G h → ∀ j, Orthogonal I (fun z => (W z (h.eval z)).coeff j) Q (j * k - spare d k)
  correlates : ∀ h, G h → ∀ z ∈ I, Q.eval z ≠ 0 → W z (h.eval z) ∈ largeSpectrum d (2⁻¹ ^ A) (derivatives ψ h z)

/-- The paper's `η₁` is `2 ^ (-localThreshold d C)`. -/
abbrev localThreshold (d C : ℕ) : ℕ := 1000 * (d + 1) * (C + 1)

/-- The paper's `E₀`: the cost of fixing the modulus, the exceptional parties and the positions in the lists. -/
abbrev localCost (d C : ℕ) : ℕ := C + (16 * 8 ^ d * (C + 1) + (d + 1)) + (2 * localThreshold d C + 1) * (d + 1)

/-- **Lemma 16.6.** Large relations in many directions are, in many of them, given by one function for each party. -/
theorem Setting.exists_local (setting : Setting I Z d k) (large₁ : 2 ^ (16 * 8 ^ d * (C + 1) * (1000 * (d + 1))) ≤ k)
    (large₂ : d * (2 * 4 ^ localThreshold d C) ^ 2 ^ d ≤ k) (hψ : ∀ z x, ‖ψ z x‖ ≤ 1)
    (dense : 2⁻¹ ^ (C * k) ≤ (directions Z k).pr G) (ρ : (ZMod p)[X] → Relation I d k)
    (hρ : ∀ h, G h → 2⁻¹ ^ (C * k) ≤ ‖(ρ h).term (derivatives ψ h)‖) :
    ∃ G₁ Q W, IsLocal I Z d k (localThreshold d C) ψ G₁ Q W ∧ 2⁻¹ ^ (localCost d C * k) ≤ (directions Z k).pr G₁ ∧
      ∀ h, G₁ h → G h ∧ ∃ σ, (ρ h).Equivalent σ ∧ ∀ z ∈ I, Q.eval z ≠ 0 → σ.poly z = W z (h.eval z) := by
  -- Replace each relation by an equivalent one whose modulus comes from a small set.
  obtain ⟨𝓠, card, small⟩ := exists_small_moduli (by omega) large₁ setting.lt_prime
  have : Nonempty (Relation I d k) := ⟨.trivial I d k⟩
  choose! σ same mem admissible using fun h hh => small I (ρ h) _ (norm_derivatives_le hψ h) (hρ h hh)
  let weak h :=
    {z ∈ I | (σ h).modulus.eval z ≠ 0 ∧ ‖corr (derivatives ψ h z) ((σ h).poly z)‖ < 2⁻¹ ^ localThreshold d C}
  have listed (h z) (hz : z ∈ I) (hq : ((σ h).modulus * vanishing (weak h)).eval z ≠ 0) :
      (σ h).poly z ∈ largeSpectrum d (2⁻¹ ^ localThreshold d C) (derivatives ψ h z) := by
    rw [eval_mul, mul_ne_zero_iff] at hq
    exact mem_largeSpectrum.2 ⟨(σ h).isPhase z, le_of_not_gt fun lt =>
      hq.2 (eval_vanishing_eq_zero.2 (mem_filter.2 ⟨hz, hq.1, lt⟩))⟩
  have parties := setting.card_le_mul
  -- Fix the modulus, and the parties whose correlation is weak.
  obtain ⟨⟨q, T⟩, -, dense⟩ := exists_likely_of_cover (s := 𝓠 ×ˢ I.powerset)
    (δ := 2⁻¹ ^ ((C + (16 * 8 ^ d * (C + 1) + (d + 1))) * k))
    (F := fun i h => h ∈ (directions Z k).support ∧ G h ∧ (σ h).modulus = i.1 ∧ weak h = i.2)
    (fun h dir hh =>
      ⟨((σ h).modulus, weak h), mem_product.2 ⟨mem h hh, mem_powerset.2 (filter_subset _ _)⟩, dir, hh, rfl, rfl⟩)
    (lt_of_lt_of_le (by positivity) dense) (by
      refine le_trans (le_trans ?_ (two_pow_mul_half_pow_le (a := 16 * 8 ^ d * (C + 1) * k + #I)
        (b := (C + (16 * 8 ^ d * (C + 1) + (d + 1))) * k) (by linarith))) dense
      gcongr
      rw [card_product, card_powerset, pow_add]
      exact_mod_cast Nat.mul_le_mul_right _ card)
  have pos := lt_of_lt_of_le (by positivity) dense
  -- Fix the positions in the lists.
  obtain ⟨W, dense⟩ := exists_local_choice (J := {z ∈ I | (q * vanishing T).eval z ≠ 0}) (x := fun h => (σ h).poly)
    (δ := 2⁻¹ ^ (localCost d C * k))
    (fun z y => card_largeSpectrum_le (large₂.trans_lt setting.lt_prime) (norm_shift_mul_conj_le (hψ z) y)) (by
      rintro h ⟨-, -, rfl, rfl⟩ z hz
      exact listed h z (mem_filter.1 hz).1 (mem_filter.1 hz).2) pos (by
      rw [show 2 * 4 ^ localThreshold d C = 2 ^ (2 * localThreshold d C + 1) by rw [pow_succ', pow_mul 2 2]; rfl,
        Nat.cast_pow, ← pow_mul]
      refine (two_pow_mul_half_pow_le ?_).trans dense
      rw [localCost, add_mul _ (_ * (d + 1)), add_comm, mul_assoc _ (d + 1) k]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((card_filter_le _ _).trans parties)) _)
  -- The weak parties are few, and we move them into the modulus.
  obtain ⟨ne, deg⟩ : q ≠ 0 ∧ q.natDegree + #T ≤ spare d k + spare d k := by
    obtain ⟨h, -, hh, rfl, rfl⟩ := Law.exists_of_pr_pos _ pos
    exact ⟨(σ h).modulus_ne_zero, Nat.add_le_add (admissible h hh).modulus_le <| le_spare <|
      (σ h).card_uncorrelated_le (norm_derivatives_le hψ h) ((same h hh).term_eq _ ▸ hρ h hh) _⟩
  refine ⟨_, q * vanishing T, W, ⟨?_, mul_ne_zero ne (vanishing_ne_zero T),
    natDegree_mul_le.trans (by rw [natDegree_vanishing]; omega), ?_, ?_⟩, dense, ?_⟩
  all_goals rintro h ⟨⟨dir, hh, rfl, rfl⟩, agree⟩
  · exact dir
  · exact fun j => (((admissible h hh).orthogonal j).mono (dvd_mul_right _ _) le_rfl).congr fun z hz hq => by
      rw [← agree z (mem_filter.2 ⟨hz, hq⟩)]
  · exact fun z hz hq => agree z (mem_filter.2 ⟨hz, hq⟩) ▸ listed h z hz hq
  · exact ⟨hh, σ h, same h hh, fun z hz hq => agree z (mem_filter.2 ⟨hz, hq⟩)⟩

end ShamirLeakage.Inverse
