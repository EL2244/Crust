import PlainMinRank.Attackers.Budget
import PlainMinRank.Attackers.Primitives
import PlainMinRank.Decomposition.Definitions
import PlainMinRank.Relations.Definitions

/-!
# The three primitives give the standing assumptions (Lemma 12.3)

The proof of Theorem 7.3 uses the primitives at the sizes `q ^ g`, where `q` is about `t ^ (1 / B)` and `g ≤ B`. There they are
strings of polynomial length, so they fool the tests if they fool polynomially larger circuits.
-/

namespace PlainMinRank.Uniform
open Filter Complexity Cryptography

variable {𝒞 : Circuits} {c M t S k F : ℕ} {ε : ℝ}

/-! ## From circuits to tests -/

theorem hint_of_circuits (h : 𝒞.HasHintingCircuits c M (Nat.log 2 t) (t ^ (4 * c + 5) * S) ε) (pos : 0 < S ∧ 0 < ε)
    (large : 400 ≤ t) (hM : M ≤ t) (two : 2 ≤ k) (hk : k ≤ 2 ^ Nat.log 2 t) : (𝒞.tests S).Hint ε M ((M * k) ^ c / 2) k := by
  refine (h.2 k two hk).hint pos.2.le pos.1 (Nat.mul_le_mul_right _ ?_)
  have labels : M * k ≤ t ^ 2 := sq t ▸ Nat.mul_le_mul hM (hk.trans (Nat.pow_log_le_self 2 (by omega)))
  have gates := (Nat.pow_le_pow_left labels c).trans (Nat.pow_le_pow_right (by positivity) (c.le_add_right 1))
  have := Nat.le_self_pow c.add_one_ne_zero (t ^ 2)
  have := Nat.le_self_pow two_ne_zero t
  rw [show t ^ (4 * c + 5) = t * ((t ^ 2) ^ (c + 1) * (t ^ 2) ^ (c + 1)) by ring]
  generalize (t ^ 2) ^ (c + 1) = n at *
  have short : hintLength M ((M * k) ^ c / 2) k ≤ 5 * n * (3 * n) := Nat.mul_le_mul (by omega) (by omega)
  have : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  linarith [Nat.mul_le_mul_right (n * n) large]

theorem pad_of_circuits {J n K : ℕ} {noise : Set (Fin J → Mat n n)} (h : 𝒞.HasPad K noise (t ^ (2 * F + 3) * S) ε) (hε : 0 ≤ ε)
    (large : 42 ≤ t) (few : K ≤ t) (members : J ≤ t) (side : n ≤ t ^ F) : (𝒞.tests S).Pad ε K noise := by
  refine h.pad hε (Nat.mul_le_mul_right _ ?_)
  have short : (K + 1) * len (Fin J → Mat n n) ≤ 2 * t * (t * (t ^ F * t ^ F)) :=
    Nat.mul_le_mul (by omega) (by simpa using Nat.mul_le_mul members (Nat.mul_le_mul side side))
  have : 0 < t * (t * (t ^ F * t ^ F)) := by positivity
  rw [show t ^ (2 * F + 3) = t * (t * (t * (t ^ F * t ^ F))) by ring]
  linarith [Nat.mul_le_mul_right (t * (t * (t ^ F * t ^ F))) large]

theorem plantedSystem_of_circuits {μ γ : ℝ} {l : ℕ} (h : 𝒞.HasPlantedSystem μ γ l (t ^ 5 * S) ε) (hε : 0 ≤ ε) (two : μ < 2)
    (large : 28 ≤ t) (hl : 2 ^ l ≤ t) : (𝒞.tests S).PlantedSystem ε μ γ l := by
  obtain ⟨P, h, solution⟩ := h
  refine ⟨P, Circuits.Indist.near h hε (Nat.mul_le_mul_right _ ?_), fun H hH => (solution H hH).imp fun W hW =>
    ⟨hW.1, by rintro rfl; exact zero_ne_one hW.2.1, hW.2.2⟩⟩
  have equations : power (2 ^ l) μ ≤ t ^ 2 := Nat.ceil_le.2 <|
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_two_pow) (show μ ≤ (2 : ℕ) by exact_mod_cast two.le)).trans
      (by rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_le_pow_left hl 2)
  have side := (Nat.pow_le_pow_right two_pos (l.sub_le 1)).trans hl
  have short : len (Fin (power (2 ^ l) μ) → Mat (2 ^ (l - 1)) (2 ^ (l - 1))) ≤ t ^ 2 * (t * t) := by
    simpa using Nat.mul_le_mul equations (Nat.mul_le_mul side side)
  linarith [Nat.mul_le_mul_right (t ^ 4) large, Nat.pow_pos (n := 4) (show 0 < t by omega)]

/-! ## The three standing assumptions of Definition 11.1 -/

variable {f : Filter Budget} [Lossy f] {κ : Constants} {B g : ℕ}

theorem div_mul_le (N : ℕ) (le : g ≤ B) : N / B * g ≤ N := (Nat.mul_le_mul_left _ le).trans (Nat.div_mul_le_self _ _)

/-- The assumption (Hinting). -/
theorem hasHints_of_circuits (hints : ∀ᶠ x in f, ∃ M ≤ unit B x.t, 𝒞.HasHintingCircuits c M (Nat.log 2 x.t) x.S x.ε)
    (low : 0 < k) (high : k ≤ B) : HasHints (𝒞.regime B f) (c * (k + 1)) k := by
  refine Circuits.eventually_regime.2 ?_
  filter_upwards [Lossy.enlarge (4 * c + 5) hints, Lossy.pos (f := f), Lossy.large (f := f) 400,
    Lossy.large_unit f (low.trans_le high) 2] with x ⟨M, hM, h⟩ pos large hq
  refine ⟨M, hM, _, ?gates, hint_of_circuits h pos large (hM.trans (unit_le B (by omega)))
    (hq.trans (Nat.le_self_pow low.ne' _)) ?labels⟩
  case gates =>
    rw [mul_comm c, pow_mul, pow_succ']
    exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hM) c)
  case labels =>
    rw [unit, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (div_mul_le _ high)

/-- The assumption (Planted). -/
theorem plantedSystem_of_primitives (primitives : ∀ᶠ x in f, 𝒞.HasPrimitives κ B (Nat.log 2 x.t) x.S x.ε) (low : 0 < g)
    (high : g ≤ B) : ∀ᶠ x in f, (𝒞.tests x.S).PlantedSystem x.ε κ.μ κ.γ (Nat.log 2 x.t / B * g) := by
  obtain ⟨-, -, -, -, two, -⟩ := κ.valid
  filter_upwards [Lossy.enlarge 5 primitives, Lossy.pos (f := f), Lossy.large (f := f) 28] with x h pos large
  exact plantedSystem_of_circuits (h.planted _ (Nat.le_mul_of_pos_right _ low) (div_mul_le _ high)) pos.2.le two large
    (Nat.pow_le_of_le_log (by omega) (div_mul_le _ high))

/-- **Lemma 12.3,** which gives the assumption (Decomposition). The pads and the hinting circuits meet the hypotheses of
Proposition 10.1, with `2 ^ ν = q ^ g` and `2 ^ z = q²`, as soon as `g` exceeds a constant. -/
theorem canDecompose_of_primitives (κ : Constants) (two_le : 2 ≤ F) : ∃ u, 0 < u ∧
    ∀ {𝒞 : Circuits} {f : Filter Budget} [Lossy f] {B g : ℕ}, (∀ᶠ x in f, 𝒞.HasPrimitives κ B (Nat.log 2 x.t) x.S x.ε) →
      u ≤ g → g ≤ B → ∀ᶠ x in f, ∃ ρ lam c M z, (𝒞.tests x.S).CanDecompose x.ε ρ lam c M F (Nat.log 2 x.t / B * g) z := by
  obtain ⟨hρ, hlam, hc, -⟩ := κ.valid
  refine ⟨max F (2 ^ 23 * κ.c * F ^ 2 * κ.lam ^ 2 * κ.ρ ^ 2 * 2), lt_max_of_lt_left (by omega), ?_⟩
  intro 𝒞 f _ B g primitives low high
  have fits : F ≤ B := (le_of_max_le_left low).trans high
  filter_upwards [Lossy.enlarge (2 * F + 3) (primitives.mono fun _ h => h.pads),
    Lossy.enlarge (4 * κ.c + 5) (primitives.mono fun _ h => h.hints), Lossy.pos (f := f), Lossy.large (f := f) 400,
    Lossy.large_log f ((25 * κ.lam * F * (F * g) * Nat.clog 2 (100 * κ.lam * F) + 1) * B)]
    with ⟨t, S, ε⟩ pads ⟨M, hM, hints⟩ pos large long
  dsimp only at *
  rw [← Nat.le_div_iff_mul_le (by omega)] at long
  have below := div_mul_le (Nat.log 2 t) high
  have le_t {n} (h : n ≤ Nat.log 2 t) : 2 ^ n ≤ t := Nat.pow_le_of_le_log (by omega) h
  refine ⟨κ.ρ, κ.lam, κ.c, M, 2 * (Nat.log 2 t / B), ⟨hρ, hlam, hc, hints.1, two_le⟩, ?pads, ?hints, ?fewInputs, ?small, ?large⟩
  case pads =>
    intro l d g' even gain secret few tall short
    have members : d ≤ Nat.log 2 t := (Nat.le_mul_of_pos_left d (by omega)).trans (few.trans below)
    have side : 2 ^ l ≤ t ^ F := (Nat.pow_le_pow_right two_pos (short.trans (Nat.mul_le_mul_left F below))).trans
      (pow_mul' 2 F _ ▸ Nat.pow_le_pow_left (le_t le_rfl) F)
    exact pad_of_circuits (pads l d g' even (le_trans (by omega) (Nat.le_mul_of_pos_left g' (by omega))) secret (few.trans below)
      tall (short.trans (Nat.mul_le_mul fits below))) pos.2.le (by omega) (le_t (secret.trans members)) (le_t members) side
  case hints =>
    exact fun k two short => hint_of_circuits hints pos large (hM.trans (le_t (Nat.div_le_self _ _))) two
      (short.trans (Nat.pow_le_pow_right two_pos below))
  case fewInputs => exact (Nat.mul_le_mul_left 2 hM).trans (pow_succ' 2 _ ▸ Nat.pow_le_pow_right two_pos (by omega))
  case small => linarith only [Nat.mul_le_mul_left (Nat.log 2 t / B) (le_of_max_le_right low)]
  case large =>
    generalize Nat.log 2 t / B = n at long
    linarith only [Nat.mul_le_mul_right n long, Nat.zero_le (n ^ 2), n.zero_le]

end PlainMinRank.Uniform
