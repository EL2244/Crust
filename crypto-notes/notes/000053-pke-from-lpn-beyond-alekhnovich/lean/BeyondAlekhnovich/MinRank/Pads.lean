import BeyondAlekhnovich.MinRank.Squaring
import BeyondAlekhnovich.MinRank.Scales
import BeyondAlekhnovich.MinRank.Zeros
import PlainMinRank.Definitions.Primitives

/-!
# Object (i): pads with a common support

These are the families of Lemma 17.2, cut down to the sizes that are asked for.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace BeyondAlekhnovich.MinRank
open Complexity Cryptography Filter Shared
open PlainMinRank (Circuits.classical compression codeword)

theorem hasPad_of_nearSpan {k j p K b N r S : ℕ} {w ε : ℝ}
    {μ : Law ((Fin k → Fam (Fin j) (Fin p) (Fin p)) × Fam (Fin j) (Fin p) (Fin p))} (h : PseudorandomGiven μ S ε)
    (form : ∀ x ∈ μ.support, NearSpan w x.1 x.2) (hK : k ≤ K) (hb : b ≤ j) (hN : N ≤ p) (hr : w * p ≤ r) :
    Circuits.classical.HasPad (V := Fin b → Mat N) K (compression r r) S ε := by
  unfold NearSpan at form
  choose! s E thin form using form
  let cut : Fam (Fin j) (Fin p) (Fin p) →ₗ[F2] Fin b → Mat N := F2.linearMap
    (.mk' (fun T i => .of fun x y => T (i.castLE hb) (x.castLE hN) (y.castLE hN)) fun _ _ => rfl)
  have onto : law cut = unif (Fin b → Mat N) := law_of_surjective cut.toAddMonoidHom
    (restrict_surjective (Fin.castLE_injective hb) (Fin.castLE_injective hN) (Fin.castLE_injective hN))
  have free : IsProj cut := (by fun_prop : IsProj fun (T : Fam (Fin j) (Fin p) (Fin p)) (i : Fin b) (x y : Fin N) =>
    T (i.castLE hb) (x.castLE hN) (y.castLE hN))
  let list (G : Fin k → Fam (Fin j) (Fin p) (Fin p)) (i : Fin K) := withZeros (fun i => cut (G i)) i
  refine ⟨μ.map fun x => (list x.1, fun i => withZeros (s x) i, cut (E x)), fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hy
    obtain ⟨A, B, hA, hB, arms⟩ := thin x hx
    obtain ⟨P₁, Q₁, hA⟩ := RankLE.exists_factors hA (Fin r) (Nat.floor_le_of_le (by simpa using hr))
    obtain ⟨P₂, Q₂, hB⟩ := (RankLE.transpose hB).exists_factors (Fin r) (Nat.floor_le_of_le (by simpa using hr))
    exact ⟨.of fun x t => P₁ (x.castLE hN) t, fun i => .of fun t y => Q₁ t (i.castLE hb, y.castLE hN),
      fun i => .of fun x t => P₂ (i.castLE hb, x.castLE hN) t, .of fun t y => Q₂ t (y.castLE hN),
      fun i => Matrix.ext fun x y => (arms ..).trans (congrArg₂ (· + ·) (hA ..) (hB ..))⟩
  · have real : (μ.map fun x => (list x.1, codeword (list x.1) (fun i => withZeros (s x) i) + cut (E x))) =
        μ.map fun x => (list x.1, cut x.2) := μ.map_congr_support fun x hx => by
      rw [codeword, sum_withZeros (s x) (fun i => cut (x.1 i)) fun i _ => by omega, form x hx]
      simp only [combine, map_add, map_sum, map_smul]
    have reduced := Indist.map_proj h (f := fun x => (list x.1, cut x.2))
      (.prodMk (.pi fun i => isProj_withZeros (.pi fun i => free.comp (by fun_prop)) i) (free.comp IsProj.id.snd))
    rw [← real] at reduced
    rw [← onto]
    exact reduced

/-- The choice of the parameter `2 ^ ℓ` and of the numbers `e` and `m` of digits, for `2 ^ d` members of side
`2 ^ l`. -/
theorem exists_digits {κ l d g A : ℕ} (hκ : 1 ≤ κ) (pos : A < g) (hd : 4 * g ≤ d) (tall : 6 * κ * d ≤ l)
    (hl : l ≤ A * (g + 1)) :
    ∃ ℓ e m, g ≤ ℓ ∧ ℓ ≤ 4 * g ∧ 0 < e ∧ κ * e ≤ m ∧ m ≤ A ∧ d ≤ ℓ * e ∧ l ≤ ℓ * m ∧ ℓ * m ≤ l - g + ℓ := by
  obtain ⟨m, below, above⟩ : ∃ m, 2 * g * m ≤ l ∧ l < 2 * g * (m + 1) :=
    ⟨_, Nat.mul_div_le .., Nat.lt_mul_div_succ _ (by omega)⟩
  have hdl : 6 * d ≤ l := by linarith [Nat.mul_le_mul_right d hκ]
  have hm : 0 < m := Nat.pos_of_ne_zero fun zero => by subst zero; omega
  obtain ⟨ℓ, lo, hi⟩ : ∃ ℓ, m * ℓ ≤ l ∧ l < m * (ℓ + 1) := ⟨_, Nat.mul_div_le .., Nat.lt_mul_div_succ _ hm⟩
  obtain ⟨e, lo', hi'⟩ : ∃ e, (ℓ + 1) * e ≤ d ∧ d < (ℓ + 1) * (e + 1) :=
    ⟨_, Nat.mul_div_le .., Nat.lt_mul_div_succ _ ℓ.succ_pos⟩
  have large : 2 * g < ℓ + 1 := Nat.lt_of_mul_lt_mul_left (a := m) (by linarith)
  have small : ℓ < 4 * g := Nat.lt_of_mul_lt_mul_left (a := m) (by linarith [Nat.le_mul_of_pos_right g hm])
  have bounded : m ≤ A := Nat.le_of_mul_le_mul_left (c := 2 * g)
    (by linarith [Nat.le_mul_of_pos_right A (show 0 < g by omega)]) (by omega)
  refine ⟨ℓ + 1, e + 1, m, by omega, small, e.succ_pos, Nat.le_of_mul_le_mul_left (c := ℓ + 1) ?_ ℓ.succ_pos, bounded, hi'.le,
    by linarith, ?_⟩
  · linarith [Nat.mul_le_mul_left κ (show (ℓ + 1) * (e + 1) ≤ 2 * d by linarith), Nat.zero_le (κ * d)]
  · rw [Nat.succ_mul, mul_comm]
    omega

theorem common_support_pads (hard : Assumption) : ∃ ρ ≥ 1, ∃ κ ≥ 1, ∀ B, 0 < B →
    OnLogScale fun N => Circuits.classical.HasCommonSupportPads ρ κ N (N / B) (B * N) := by
  obtain ⟨a, κ, hκ, short⟩ := squaring hard
  have one (e m : ℕ) : OnLogScale fun ℓ S ε => 0 < e ∧ κ * e ≤ m → ∀ K b N r : ℕ, (2 ^ ℓ) ^ a ≤ K → b ≤ (2 ^ ℓ) ^ e →
      N ≤ (2 ^ ℓ) ^ m → (2 ^ ℓ) ^ m ≤ r * 2 ^ ℓ → Circuits.classical.HasPad (V := Fin b → Mat N) K (compression r r) S ε := by
    refine .of_imp fun sizes => ?_
    obtain ⟨μ, looks, form⟩ := short e m sizes.1 sizes.2 e le_rfl (.digits e) (.digits m)
    refine .of_polynomially (Q := fun n S ε => ∀ K b N r : ℕ, n ^ a ≤ K → b ≤ n ^ e → N ≤ n ^ m → n ^ m ≤ r * n →
      Circuits.classical.HasPad (V := Fin b → Mat N) K (compression r r) S ε) looks (monotonic_indist _ _) ?_
    filter_upwards [form, eventually_gt_atTop 0] with n form pos S ε h K b N r hK hb hN hr
    refine hasPad_of_nearSpan h form hK hb hN ?_
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    exact_mod_cast hr
  refine ⟨2 * a + 2, by omega, κ, hκ, fun B hB => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, ∀ N g, N / B ≤ 2 * (2 * a + 2) * g → N ≤ A * (g + 1) := ⟨B * (2 * (2 * a + 2)), fun N g h =>
    (Nat.lt_mul_div_succ N hB).le.trans ((Nat.mul_le_mul_left B (by rw [Nat.mul_succ _ g]; omega)).trans (mul_assoc ..).ge)⟩
  -- Only a bounded number of pairs of exponents occur.
  refine ((OnLogScale.forall_le (fun e => OnLogScale.forall_le (one e) (B * A)) (B * A)).comparable A).imp ?_
  filter_upwards [eventually_comparable (eventually_gt_atTop (B * A)) A] with N large S ε h l d g _ hg hd _ tall hl
  obtain ⟨ℓ, e, m, lower, upper, pos, hem, bounded, members, side, width⟩ := exists_digits hκ (large g (hA N g hg))
    (by linarith [Nat.zero_le (a * g)]) tall (hl.trans ((Nat.mul_le_mul_left B (hA N g hg)).trans (mul_assoc ..).ge))
  have secret : ℓ * a ≤ 2 * (2 * a + 2) * g := by linarith [Nat.mul_le_mul_right a upper, Nat.zero_le g]
  refine h ℓ ((hA N g hg).trans (Nat.mul_le_mul_left A (Nat.succ_le_succ lower))) e
    ((Nat.le_mul_of_pos_left e hκ).trans (hem.trans bounded)) m bounded ⟨pos, hem⟩ _ _ _ _ ?_ ?_ ?_ ?_
  all_goals
    simp only [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by assumption)

end BeyondAlekhnovich.MinRank
