import Vrf.Lattice.Proof.Gaps.Exhaust
/-! # The search for a gap, with the exceptions of the key apart -/
noncomputable section
namespace Vrf.Lattice.Gaps
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {P : Params} {rule : Rule}

/-- The exceptions that read the key alone. -/
def BadKey (h : ℝ≥0∞) (S : Secrets P) (K : Head P) (K7 : Binding P) : Prop :=
  (¬ S.Short P.a ∨ Math.Negacyclic.Deep P.m S.k) ∨ h < heaviest K K7
/-- The share of b with a low rate under some admissible claim. -/
def slow (r : ℝ) (K : Head P) (K7 : Binding P) : ℝ≥0∞ := mean (inputLaw P) fun b => ind (∃ claim, ClaimOk P claim ∧ rate K K7 b claim < r)

theorem badKey_le (hL : Streams.Long P) (hn : P.n0 ≤ 8) {e₁ e₂ : ℝ} {t : ℕ} (hU : UnclearAt P e₂) (hK : ShortKeys P e₁) (hT : Tags P t)
    (seed : Seed) :
    overKeys (P := P) seed (fun k => ind (BadKey (2⁻¹ ^ ((t - 170) / 2)) k.S k.K k.K7)) ≤ .ofReal (2⁻¹ ^ e₁ + 2⁻¹ ^ 169) := by
  have near : statDist ((unif P.Stream).map (Secrets.draw P)) (Streams.idealSecrets P) ≤ 256 * P.n0 / 2 ^ 191 + 2⁻¹ ^ 3000 := by
    have := (statDist_map _ _ Prod.fst).trans (Streams.Main.key P hL)
    rwa [Streams.both_fst, PMF.map_comp] at this
  have a := mean_le_near near (φ := fun S => ind (¬ S.Short P.a ∨ Math.Negacyclic.Deep P.m S.k)) fun _ => ind_le_one _
  rw [mean_map] at a
  have a' := a.trans (add_le_add ((mean_ind_or_le ..).trans (add_le_add (mean_le_of_mass hK) (mean_le_of_mass hU.2))) le_rfl)
  refine le_trans (b := _ + .ofReal (2⁻¹ ^ 170)) (le_trans ?_ (add_le_add a' le_rfl)) ?_
  · rw [← mean_add_const]
    refine mean_mono _ fun s _ => ?_
    have c := mean_le_of_mass (hT (Secrets.draw P s)).2
    simp only [mean_bind', mean_pure', bindingLaw, mean_map] at c
    refine le_trans (mean_mono _ fun A _ => (mean_ind_or_le ..)) ?_
    simp only [mean_add, mean_const, keyOf]
    exact add_le_add le_rfl c
  · rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> try positivity
    have b : (2⁻¹ : ℝ) ^ 5000 ≤ 2⁻¹ ^ 300 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    have : (0 : ℝ) < 2⁻¹ ^ 200 := by positivity
    have s := small_le hn
    refine ENNReal.ofReal_le_ofReal ?_
    generalize (2⁻¹ : ℝ) ^ 5000 = x₁, (2⁻¹ : ℝ) ^ 3000 = x₂, (2⁻¹ : ℝ) ^ 300 = x₃, (2⁻¹ : ℝ) ^ 200 = x₄ at b this s ⊢
    linarith only [s, b, this]
theorem slow_le {r : ℝ} (hS : Succeeds P r) (seed : Seed) : overKeys (P := P) seed (fun k => slow r k.K k.K7) ≤ .ofReal (2⁻¹ ^ 300) :=
  mean_le _ fun s _ => by
    have b := mean_le_of_mass (hS (Secrets.draw P s))
    simp only [mean_bind', mean_pure', bindingLaw, mean_map] at b
    exact b
theorem tries_lt : (2 : ℝ) ^ 256 * (43 / 50) ^ 4096 ≤ 2⁻¹ ^ 300 := by
  have : 2 ^ 256 * 43 ^ 4096 * 2 ^ 300 ≤ 50 ^ 4096 := by decide +kernel
  rw [div_pow, inv_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast this
/-- Under a key that is no exception, a cell fails for an unclear claim, a low rate, or 4,096 failures under some rnd. -/
theorem share_good {e₁ e₂ ε r : ℝ} {t : ℕ} (h : Meets P e₁ e₂) (hU : UnclearAt P e₂) (hp : Precision P ε) (hε : 40 ≤ ε) (ht : 270 ≤ t)
    (r0 : 0.15 ≤ r) (r1 : r ≤ 1) (hr : Precise P rule) {k : SecretKey P} (w : k.S.s0.inner k.S.s0 = P.weight)
    (good : ¬ BadKey (2⁻¹ ^ ((t - 170) / 2)) k.S k.K k.K7) :
    share rule k ≤ slow r k.K k.K7 + .ofReal (2⁻¹ ^ e₂ + 2⁻¹ ^ 300) := by
  obtain ⟨η₁, η₂, hη, h₁, h₂⟩ := hp
  simp only [BadKey, not_or, not_not] at good
  obtain ⟨⟨short, flat⟩, light⟩ := good
  have h₂ := h₂ rule hr _ short w
  have hη' : η₁ + η₂ ≤ 2⁻¹ ^ 40 := hη.trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by exact_mod_cast hε))
  have hβ := (beta_lt (n := (t - 170) / 2) ((statDist_nonneg _ _).trans h₁) ((statDist_nonneg _ _).trans (h₂ 0 0)) hη' r1 (by omega)).trans
    (ENNReal.ofReal_le_ofReal (q := 43 / 50) (by norm_num at r0 ⊢; linarith))
  refine (share_le h.sized h.walk h₁ (fun _ => h₂) hβ).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc, add_comm (slow ..)]
  refine add_le_add ((mean_ind_mono _ fun b _ e => ?_).trans
    ((mean_ind_or_le ..).trans (add_le_add (mean_le_of_mass (hU.1 _ flat)) le_rfl))) ?_
  · exact e.imp (·.resolve_left (not_not.2 short)) (·.resolve_right light)
  · rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal tries_lt
theorem split_of {e₁ e₂ ε r c f : ℝ} {t : ℕ} (h : Meets P e₁ e₂) (hU : UnclearAt P e₂) (hS : Succeeds P r) (hT : Tags P t)
    (hp : Precision P ε) (hε : 40 ≤ ε) (ht : 270 ≤ t) (r0 : 0.15 ≤ r) (r1 : r ≤ 1)
    (hc : (2⁻¹ : ℝ) ^ e₁ + 2⁻¹ ^ 169 ≤ 2⁻¹ ^ c) (hf : (2⁻¹ : ℝ) ^ e₂ + 2⁻¹ ^ 299 ≤ 2⁻¹ ^ f) : NoGapsBut P c f := fun rule hr A q d n N cA sA => by
  have hW : 0 ≤ work q d (n + N + 1) := sq_nonneg _
  refine gaps_le_of h.sized h.correct A cA sA (by positivity) fun seed => ?_
  generalize work q d (n + N + 1) = W at hW ⊢
  calc _ ≤ overKeys seed fun k => ind (BadKey (2⁻¹ ^ ((t - 170) / 2)) k.S k.K k.K7) +
        .ofReal W * (slow r k.K k.K7 + .ofReal (2⁻¹ ^ e₂ + 2⁻¹ ^ 300)) :=
        mean_mono _ fun s _ => mean_mono _ fun A _ => mean_mono _ fun s7 _ => by
          by_cases bad : BadKey (2⁻¹ ^ ((t - 170) / 2)) (keyOf seed s A s7).S (keyOf seed s A s7).K (keyOf seed s A s7).K7
          · exact (min_le_left ..).trans (le_add_right (ind_pos bad).ge)
          · exact (min_le_right ..).trans (le_add_left
              (mul_le_mul_right (share_good (k := keyOf seed s A s7) h hU hp hε ht r0 r1 hr (inner_draw h.long.2.2.1 s) bad) _))
    _ ≤ _ := by
      have a := badKey_le h.long h.rank hU h.short hT seed
      have b := slow_le hS seed
      simp only [overKeys, mean_add, mean_mul, mean_const] at a b ⊢
      refine (add_le_add a (mul_le_mul_right (add_le_add b le_rfl) _)).trans ?_
      rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_add] <;> try positivity
      refine ENNReal.ofReal_le_ofReal (add_le_add hc (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hf) hW))
      rw [show 300 = 299 + 1 from rfl, pow_succ]; ring
/-- A sum of two powers of 1/2, in tenths of a bit. -/
theorem tenth_of {x y : ℝ} (a b m n : ℕ) (c : ℚ) (hx : a ≤ x * b) (hy : y = n / 10)
    (h : (b ≠ 0 ∧ 0 ≤ c ∧ 2⁻¹ ^ a ≤ c ^ b) ∧ (c + 2⁻¹ ^ m) ^ 10 ≤ 2⁻¹ ^ n) : (2⁻¹ : ℝ) ^ x + 2⁻¹ ^ m ≤ 2⁻¹ ^ y := by
  have := (Rat.cast_le (K := ℝ)).2 h.2
  push_cast at this
  exact (add_le_add (half_le a b c hx h.1) le_rfl).trans (Walk.le_tenth hy this)
end Vrf.Lattice.Gaps
