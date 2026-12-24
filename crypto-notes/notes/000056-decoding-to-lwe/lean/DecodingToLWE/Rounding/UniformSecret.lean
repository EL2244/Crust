import DecodingToLWE.Rounding.Intervals

/-! # A change of basis makes the secret uniform

Nothing can be added to a rounded value, so the secret (1, x) is randomized by changing the vectors alone. One shear adds a
uniform x₀ to x. Another replaces the entry 1 by 1 + ⟨v, x⟩ for a uniform v, which is uniform unless the entries of x and the
modulus have a common factor. The paper uses a uniform invertible matrix in place of the second shear. -/

noncomputable section
namespace DecodingToLWE
open Complexity Cryptography Matrix
variable {q n K : ℕ} [NeZero q]

/-- Bézout's identity. The integers in the ideal that the entries of `x` generate are the multiples of one number `d`. -/
theorem exists_common_divisor (x : Fin n → ZMod q) : ∃ d : ℕ, d ∣ q ∧ (∀ j, d ∣ (x j).val) ∧ ∃ v, v ⬝ᵥ x = d := by
  obtain ⟨d, mem⟩ : ∃ d : ℕ, ∀ a : ℕ, (a : ZMod q) ∈ Ideal.span (Set.range x) ↔ d ∣ a :=
    ⟨_, fun a => by rw [← Int.cast_natCast, Int.cast_mem_ideal_iff, Int.natCast_dvd_natCast]⟩
  exact ⟨d, (mem q).1 (by simp), fun j => (mem _).1 (by simp [Ideal.mem_span_range_self]),
    Ideal.mem_span_range_iff_exists_fun.1 ((mem d).2 dvd_rfl)⟩

theorem pr_dvd_val {d : ℕ} [NeZero d] (h : d ∣ q) : (unif (ZMod q)).pr (d ∣ ·.val) = 1 / d := by
  have := pr_unif_comp (law_of_surjective (ZMod.castHom h (ZMod d)).toAddMonoidHom (ZMod.castHom_surjective h)) (· = 0)
  rw [pr_unif_eq, ZMod.card] at this
  refine (Law.pr_congr _ fun x => ?_).trans this
  rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val]
  rfl

/-- The entries of a uniform vector rarely have a common factor with `q`. The factor `d` has probability at most d⁻ⁿ, and the sum
of d⁻² over d ≥ 2 is at most 1. -/
theorem pr_common_factor (hn : 2 ≤ n) : ((unif (Fin n → ZMod q)).pr fun x => ¬∃ v, v ⬝ᵥ x = 1) ≤ 4 / 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have factor (x : Fin (k + 2) → ZMod q) (bad : ¬∃ v, v ⬝ᵥ x = 1) : ∃ d ∈ Finset.Ioo 1 (q + 1), d ∣ q ∧ ∀ j, d ∣ (x j).val := by
    obtain ⟨d, hq, hx, v, hv⟩ := exists_common_divisor x
    have := Nat.le_of_dvd (NeZero.pos q) hq
    have := Nat.pos_of_dvd_of_pos hq (NeZero.pos q)
    have : d ≠ 1 := fun one => bad ⟨v, by rw [hv, one, Nat.cast_one]⟩
    exact ⟨d, Finset.mem_Ioo.2 (by omega), hq, hx⟩
  have rare (d : ℕ) (two : 2 ≤ d) :
      ((unif (Fin (k + 2) → ZMod q)).pr fun x => d ∣ q ∧ ∀ j, d ∣ (x j).val) ≤ (2 ^ k)⁻¹ * ((d : ℝ) ^ 2)⁻¹ := by
    have : NeZero d := ⟨by omega⟩
    by_cases h : d ∣ q
    · simp only [h, true_and]
      rw [pr_unif_forall fun y : ZMod q => d ∣ y.val, pr_dvd_val h, Fintype.card_fin, one_div, inv_pow, pow_add, mul_inv]
      gcongr
      exact_mod_cast two
    · simp only [h, false_and, Law.pr_false]; positivity
  calc _ ≤ ∑ d ∈ Finset.Ioo 1 (q + 1), (2 ^ k)⁻¹ * ((d : ℝ) ^ 2)⁻¹ := (Law.pr_mono _ factor).trans <|
        (Law.pr_exists_mem_le _ _ _).trans (Finset.sum_le_sum fun d h => rare d (Finset.mem_Ioo.1 h).1)
    _ ≤ (2 ^ k)⁻¹ * (2 / ((1 : ℕ) + 1)) := by rw [← Finset.mul_sum]; gcongr; exact sum_Ioo_inv_sq_le 1 _
    _ = _ := by rw [pow_add]; field_simp; norm_num

/-- So the new secret is nearly uniform. -/
theorem close_sheared_secret (hn : 2 ≤ n) : Close (4 / 2 ^ n)
    ((unif (Fin n → ZMod q)).bind fun x => (unif (Fin n → ZMod q)).map fun v => vecCons (1 + v ⬝ᵥ x) x) (unif _) := by
  rw [show unif (Fin (n + 1) → ZMod q) = (unif (Fin n → ZMod q)).bind fun x => (unif (ZMod q)).map (vecCons · x) from
    Law.ext' ex_unif_vecCons]
  refine (Close.of_bad _ fun x good => ?_).mono (pr_common_factor hn)
  obtain ⟨u, hu⟩ := not_not.1 good
  have onto : law (· ⬝ᵥ x) = unif (ZMod q) :=
    law_of_surjective (AddMonoidHom.mk' (· ⬝ᵥ x) fun _ _ => add_dotProduct ..) fun y =>
      ⟨y • u, (smul_dotProduct y u x).trans (by rw [hu, smul_eq_mul, mul_one])⟩
  exact (law_comp onto fun y => vecCons (1 + y) x).trans (law_comp (law_add_left 1) (vecCons · x))

/-- The change of basis, applied to a vector. -/
def shearVector (x₀ v : Fin n → ZMod q) (a : Fin (n + 1) → ZMod q) : Fin (n + 1) → ZMod q :=
  vecCons (a 0 + vecTail a ⬝ᵥ -x₀) (vecTail a + (a 0 + vecTail a ⬝ᵥ -x₀) • -v)

/-- **A uniform secret is as hard as any secret with first entry 1**, whatever the label. -/
theorem Attackers.CannotLearn.change_basis {L : Type} [Bits L] {𝒜 : Attackers} {secret : Law (Fin n → ZMod q)}
    {label : ZMod q → Law L} (h : 𝒜.CannotLearn (secret.map (vecCons 1)) label (K ^ 50)) (bounds : Bounds K q (n + 1))
    (short : len L ≤ K) (two : 2 ≤ n) (negligible : (4 / 2 ^ n : ℝ) ≤ 1 / (K ^ 4 : ℕ)) :
    𝒜.CannotLearn (unif (Fin (n + 1) → ZMod q)) label K := by
  refine h.keep_labels bounds short ((unif (Fin n → ZMod q)).prod (unif (Fin n → ZMod q))) (.pure ())
    (fun γ _ => shearVector γ.1 γ.2) (fun γ x => vecCons (1 + γ.2 ⬝ᵥ (γ.1 + vecTail x)) (γ.1 + vecTail x))
    (fun γ _ => ?efficient) ?secrets (fun γ => ?uniform) (fun γ _ a x hx => ?right) rfl
  case efficient =>
    have ⟨_, _, _, _⟩ := bounds
    have : n ≤ K := by omega
    have entry (j : Fin (n + 1)) : IsProj fun a : Fin (n + 1) → ZMod q => a j := .apply j
    have first := bounds.add ((entry 0).hasCirc (s := 0)) (bounds.dot_const (f := vecTail) (.pi fun j => entry j.succ) (-γ.1))
    have rest := HasCirc.pi_const (f := fun (a : Fin (n + 1) → ZMod q) j => a j.succ + (a 0 + vecTail a ⬝ᵥ -γ.1) * -γ.2 j)
      fun j => bounds.add ((entry j.succ).hasCirc (s := 0)) (bounds.mul_const first _)
    exact (isProj_vecCons.comp_circ (first.prodMk rest)).mono (by poly)
  case secrets =>
    refine ((Close.of_eq (Law.ext' fun F => ?_) le_rfl).trans (close_sheared_secret two)).mono (by rwa [zero_add])
    simp only [Law.prod, Law.ex_bind, Law.ex_map, tail_cons]
    refine ((Law.ex_congr _ fun _ => Law.ex_comm ..).trans (Law.ex_comm ..)).trans ?_
    exact (secret.ex_congr fun x => ex_unif_comp (law_add_right x) fun x =>
      (unif (Fin n → ZMod q)).ex fun v => F (vecCons (1 + v ⬝ᵥ x) x)).trans (secret.ex_const _)
  case uniform =>
    refine law_bijective (e := shearVector γ.1 γ.2) (Finite.injective_iff_bijective.1 fun a b same => ?_)
    have head : a 0 + vecTail a ⬝ᵥ -γ.1 = b 0 + vecTail b ⬝ᵥ -γ.1 := congrFun same 0
    have tail : vecTail a = vecTail b := by
      simpa only [shearVector, tail_cons, head, add_left_inj] using congrArg vecTail same
    rw [tail, add_left_inj] at head
    exact funext fun j => j.cases head (congrFun tail)
  case right =>
    obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 hx
    refine congrArg label ?_
    rw [shearVector, cons_dotProduct_cons, dotProduct_cons]
    simp only [tail_cons, vecHead, add_dotProduct, smul_dotProduct, neg_dotProduct, dotProduct_neg, dotProduct_add, smul_eq_mul]
    ring

end DecodingToLWE
