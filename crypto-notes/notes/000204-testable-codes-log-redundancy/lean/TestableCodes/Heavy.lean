import TestableCodes.Construction
import TestableCodes.Heavy.Rank
import TestableCodes.Heavy.Sliding

/-!
# One heavy window makes many (Section 5)

A window is heavy for a word if no `D` errors explain its checks. In a heavy window a random hash often has more than
`D` odd buckets (`Heavy/RandomHash.lean`). Here we show that this evidence cannot be confined to a few windows.

A window is heavy if and only if some minor of size `D + 1` is nonzero (`Heavy/Rank.lean`). Bits vanish far too often to
resemble polynomials of low degree, so we change basis from the bits of a symbol `y` to its powers `y, y², y⁴, …`. In
the new basis the minor is a sum of products of `(D + 1) K` such powers, which vanishes everywhere or almost nowhere as
the window slides (`Heavy/Sliding.lean`).
-/

noncomputable section

namespace TestableCodes.Labels
open Finset Matrix

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν n a b K D : ℕ} {δ : ℝ} {Λ : LocalCodes F r δ}
  (Z : Labels Λ ν n) {w : Word n} {t : WindowType} {g : G F ν}

/-- The powers `y ^ 2 ^ s` of the symbols `y` that a window shows. -/
def powers (t : WindowType) (g : G F ν) (z : Position n) (p : (Fin 3 → F) × Fin (bits F)) : F :=
  Z.label z (t.point g p.1) ^ 2 ^ (p.2 : ℕ)

/-- Over `F`, a bit of a symbol is a linear combination of its powers, -/
theorem form_affine_in_powers (ℓ : Z.forms (window t g)) :
    HasDegreeLEIn (Z.powers t g) (fun z => algebraMap F₂ F (ℓ.1 ⬝ᵥ z)) 1 := by
  obtain ⟨c, hc⟩ := (Z.range_windowForm t g).ge ℓ.2
  refine hasDegreeLEIn_one_iff.2 ⟨fun p => c p.1 ^ 2 ^ (p.2 : ℕ), 0, fun z => ?_⟩
  rw [← hc, add_zero, Fintype.sum_prod_type, windowForm_apply, sum_dotProduct, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [bit_dotProduct, FiniteField.algebraMap_trace_eq_sum_pow, Alphabet.finrank_eq, Nat.card_zmod, sum_range]
  simp only [powers, mul_pow]

/-- and a power is a linear combination of the bits. -/
theorem power_affine_in_forms (p : (Fin 3 → F) × Fin (bits F)) :
    HasDegreeLEIn (fun z (ℓ : Z.forms (window t g)) => algebraMap F₂ F (ℓ.1 ⬝ᵥ z)) (Z.powers t g · p) 1 := by
  let dual := Module.finBasis F₂ F
  let basis := dual.traceDual
  have hdual (y i) : basis.repr y i = Algebra.trace F₂ F (dual i * y) := by simp [basis, mul_comm]
  -- The coordinates of a symbol in this basis are bits, and raising to a power of `2` is linear over `F₂`.
  let ℓ (i) : Z.forms (window t g) := ⟨Z.bit (t.point g p.1) (dual i), Z.bit_mem_forms (Set.mem_range_self p.1) _⟩
  have expand (z) : ∑ i, algebraMap F₂ F ((ℓ i).1 ⬝ᵥ z) * basis i ^ 2 ^ (p.2 : ℕ) = Z.powers t g z p := by
    have linear := congrArg (FiniteField.frobeniusAlgHom F₂ F ^ (p.2 : ℕ)) (basis.sum_repr (Z.label z (t.point g p.1)))
    simp only [map_sum, map_smul] at linear
    simpa only [FiniteField.frobeniusAlgHom_pow_apply, ZMod.card, hdual, Algebra.smul_def, ℓ, bit_dotProduct, powers]
      using linear
  exact .congr (.sum fun i _ => .mul_const (.coord (ℓ i)) _) expand

/-- So a window is heavy if and only if the pairing between the monomials in the powers has rank greater than `D`. -/
theorem heavy_iff (large : leastDegree D ≤ a + b) (ha : D ≤ a) (hb : D ≤ b) :
    D < weight (Z.localChecks (a + b) (window t g)) w ↔
      D < pairingRank (fun z => algebraMap F₂ F (w z)) (Z.powers t g) a b := by
  have := Fintype.ofFinite (Z.forms (window t g))
  rw [lt_weight_iff_lt_pairingRank large ha hb, ← pairingRank_map (algebraMap F₂ F),
    (pairingRank_mono Z.form_affine_in_powers).antisymm (pairingRank_mono Z.power_affine_in_forms)]

variable [NeZero ν]

/-- A minor that is nonzero in one window is nonzero in most. -/
theorem few_small_ranks (few : (D + 1) * (a + b) ≤ r) {w : Position n → F}
    (large : D < pairingRank w (Z.powers t g) a b) :
    ((unif (G F ν)).pr fun g => pairingRank w (Z.powers t g) a b ≤ D) ≤ 4 * δ := by
  obtain ⟨rows, columns, nonzero⟩ := le_rank_iff_exists_minor.1 (Nat.succ_le_of_lt large)
  obtain ⟨M, _, c, z, expand⟩ := exists_minor_eq_sum w (D + 1) a b
  -- Each factor of a monomial is a power of a symbol, or else the constant `1`, which is also a word of `ℬ`.
  let factor (p : Fin (D + 1) × (Fin a ⊕ Fin b)) := p.2.elim (rows p.1) (columns p.1)
  have shape (p) : ∃ (f : Position n → G F ν → F) (x : Fin 3 → F) (s : ℕ), (∀ z, f z ∈ Λ.twoSided ν) ∧
      ∀ g z, (factor p).elim 1 (Z.powers t g z) = f z (t.point g x) ^ 2 ^ s := by
    obtain _ | ⟨x, s⟩ := factor p
    · exact ⟨fun _ _ => 1, 0, 0, fun _ => Λ.one_mem_twoSided, fun _ _ => (one_pow _).symm⟩
    · exact ⟨Z.label, x, s, Z.label_mem, fun _ _ => rfl⟩
  choose f x s codeword shape using shape
  have minor (g) : ((pairing w (monomial (Z.powers t g)) (monomial (Z.powers t g))).submatrix rows columns).det =
      ∑ m, c m * ∏ p, f p (z m p) (t.point g (x p)) ^ 2 ^ s p := by
    simp only [← shape]
    exact expand fun p z => (factor p).elim 1 (Z.powers t g z)
  refine le_trans (Law.pr_mono _ fun g small => ?_)
    (Λ.few_zeros_sliding (by simpa using few) c s (fun m p => codeword p (z m p)) t x (minor g ▸ nonzero))
  -- Where the rank is at most `D`, the minor vanishes.
  rw [← minor]
  by_contra nonzero
  exact Nat.not_succ_le_self D ((le_rank_iff_exists_minor.2 ⟨rows, columns, nonzero⟩).trans small)

/-- **Lemma 5.4.** If one window is heavy, then at most a fraction `4 δ` of the windows of its type are light. -/
theorem few_light_windows (large : leastDegree D ≤ K) (few : (D + 1) * K ≤ r)
    (heavy : D < weight (Z.localChecks K (window t g)) w) :
    ((unif (G F ν)).pr fun g => weight (Z.localChecks K (window t g)) w ≤ D) ≤ 4 * δ := by
  have := (four_mul_le_leastDegree D).trans large
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, K = a + b ∧ D ≤ a ∧ D ≤ b := ⟨K / 2, K - K / 2, by omega⟩
  simpa only [← not_lt, Z.heavy_iff large ha hb] using Z.few_small_ranks few ((Z.heavy_iff large ha hb).1 heavy)

end TestableCodes.Labels
