import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.ThreeObjects.InvertingToDistinguishing.BalanceAndKeyTest

/-! # Pseudorandom noisy samples hide the key

If enough noisy samples of a predicate are pseudorandom, then no small circuit lists two candidates that include the key
with probability above 1/4 (`testSt`). The distinguisher tests whether some candidate disagrees with less than a
fraction 1/2 - 1/(8(b + 1)) of the samples.

This belongs to step 7 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open KeySearch

/-- Hoeffding's bound: among M ≥ 2S²(T + 1) trials, the frequency of an event is within 1/S of its probability, except
with probability 2^-T. -/
theorem rare_frequency_far_from_probability {α : Type} [Finite α] [Nonempty α] (f : α → F2) {M S T : ℕ} (hS : 0 < S)
    (h : 2 * S ^ 2 * (T + 1) ≤ M) :
    Rare T fun X : Fin M → α => 1 / (S : ℝ) < |(#{i | f (X i) = 1} : ℝ) / M - (unif α).pr fun c => f c = 1| := by
  have M0 : 0 < M := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos two_pos (Nat.pow_pos hS)) T.succ_pos) h
  have : Nonempty (Fin M) := ⟨⟨0, M0⟩⟩
  refine (rare_lt_abs_pr_sub (K := Fin M) (fun c => f c = 1) hS (by rw [Fintype.card_fin]; exact h)).mono fun X hX => ?_
  rw [pr_unif (Fin M), Fintype.card_fin]
  exact hX

/-- A noise bit is 1 with probability at most a/(b + 1). -/
theorem pr_noise_bit_le_rate (a b : ℕ) : ((unif (Fin (b + 1))).pr fun c => nz a c = 1) ≤ a / (b + 1 : ℕ) := by
  rw [pr_unif, Fintype.card_fin]
  have : #{c : Fin (b + 1) | nz a c = 1} ≤ #(range a) := Finset.card_le_card_of_injOn (fun c => c.1) (fun c hc => by
    have h := (mem_filter.1 hc).2
    refine mem_range.2 (Classical.byContradiction fun n => ?_)
    rw [nz, ite_eq_right n] at h
    exact absurd h (by decide)) fun c _ c' _ e => Fin.ext e
  rw [card_range] at this
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 this) (by positivity)

/-- The number of noisy samples that are flipped rarely reaches the threshold, so the true key passes the test. -/
theorem rare_noise_reaches_threshold {a b M T : ℕ} (ab : 2 * a ≤ b) (h : 2 * (8 * (b + 1)) ^ 2 * (T + 1) ≤ M) :
    Rare T fun X : Fin M → Fin (b + 1) => (4 * b + 3) * M / (8 * (b + 1)) ≤ #{i | nz a (X i) = 1} := by
  refine (rare_frequency_far_from_probability (nz a) (by omega) h).mono fun X hX => lt_abs.2 (.inl ?_)
  generalize #{i | nz a (X i) = 1} = n at *
  have SM : 8 * (b + 1) ≤ M := le_trans (by nlinarith [Nat.zero_le T, Nat.zero_le b, Nat.zero_le (T * (b + 1) ^ 2)]) h
  have d := Nat.lt_mul_div_succ ((4 * b + 3) * M) (show 0 < 8 * (b + 1) by omega)
  have d2 := Nat.mul_le_mul_left (8 * (b + 1)) (Nat.add_le_add_right hX 1)
  have d3 : (8 * a + 2) * M ≤ (4 * b + 2) * M := Nat.mul_le_mul_right _ (by omega)
  have d4 : (8 * a + 1) * M < n * (8 * (b + 1)) := by nlinarith
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have B0 : (0 : ℝ) < (b + 1 : ℕ) := Nat.cast_pos.2 b.succ_pos
  have d5 : ((8 * a + 1 : ℕ) : ℝ) / (8 * (b + 1) : ℕ) < n / M := by
    rw [div_lt_div_iff₀ (by positivity) M0]; exact_mod_cast d4
  have e : ((8 * a + 1 : ℕ) : ℝ) / (8 * (b + 1) : ℕ) = a / (b + 1 : ℕ) + 1 / (8 * (b + 1) : ℕ) := by
    rw [Nat.cast_mul 8 (b + 1), Nat.cast_add (8 * a), Nat.cast_mul 8 a]
    generalize ((b + 1 : ℕ) : ℝ) = y at *
    push_cast; field_simp
  have := pr_noise_bit_le_rate a b
  linarith

/-- A uniform string is rarely within the threshold of a fixed string v, so a fixed key fails the test on uniform
samples. -/
theorem rare_uniform_within_threshold {b M T : ℕ} (h : 2 * (8 * (b + 1)) ^ 2 * (T + 1) ≤ M) (v : V M) :
    Rare T fun y : V M => #{i | (y + v) i = 1} < (4 * b + 3) * M / (8 * (b + 1)) := by
  refine Rare.comp_equiv (P := fun y : V M => #{i | y i = 1} < (4 * b + 3) * M / (8 * (b + 1))) (Equiv.addRight v) ?_
  refine (rare_frequency_far_from_probability (fun c : F2 => c) (by omega) h).mono fun X hX => lt_abs.2 (.inr ?_)
  rw [pr_unif_eq, ZMod.card]
  generalize #{i | X i = 1} = n at *
  have d := Nat.div_mul_le_self ((4 * b + 3) * M) (8 * (b + 1))
  have d4 : n * (8 * (b + 1)) < (4 * b + 3) * M := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hX (by omega)) d
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => by rw [e] at d4; omega)
  have d5 : (n : ℝ) / M < ((4 * b + 3 : ℕ) : ℝ) / (8 * (b + 1) : ℕ) := by
    rw [div_lt_div_iff₀ M0 (by positivity)]; exact_mod_cast d4
  have e : ((4 * b + 3 : ℕ) : ℝ) / (8 * (b + 1) : ℕ) + 1 / (8 * (b + 1) : ℕ) = 1 / (2 : ℕ) := by
    rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]; push_cast; ring
  linarith

/-- With probability at most 1/4, one of two candidates has the same noiseless outputs as the key. Such a candidate
would pass the test, whereas on uniform samples it is likely that no key at all does. -/
theorem pr_candidate_matches_outputs_le {k : ℕ} {P : V k → F2} {a b u M s τ : ℕ} (ab : 2 * a ≤ b) (hu : u ≤ τ)
    (hk : k ≤ τ) (hM : M ≤ 2 ^ τ) (big : 768 * (b + 1) ^ 2 * 2 ^ u ≤ M)
    (H : Uni P a b u (Fin M) (s + 2 ^ (768 * τ + 768)) (1 / 8)) (L : Type) [Fintype L]
    (C : (Fin M → Fin k → V u) × V M → L → V u → F2) (hL : Fintype.card L ≤ 2) (hC : HasCirc C s) :
    ((unif ((Fin M → Fin k → V u) × (V u → F2) × (Fin M → Fin (b + 1)))).pr fun ω =>
      ∃ l, AnyPredicate.labs P (C (ω.1, lab P a ω.1 ω.2.1 ω.2.2) l) ω.1 = AnyPredicate.labs P ω.2.1 ω.1) ≤ 1 / 4 := by
  -- The distinguisher answers 1 if every candidate disagrees with at least θ of the samples.
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (4 * b + 3) * M / (8 * (b + 1)) := ⟨_, rfl⟩
  have t := HasCirc.prod (univ : Finset L) fun l _ => (hasCirc_threshold (0 : V M) θ).comp
    (HasCirc.add (s := 0)
      (IsProj.hasCirc (f := fun w : ((Fin M → Fin k → V u) × V M) × (L → V u → F2) => w.1.2) (by fun_prop))
      (AnyPredicate.hasCirc_goldreich (α := ((Fin M → Fin k → V u) × V M) × (L → V u → F2)) P (z := fun w => w.1.1)
        (x := fun w => w.2 l) (by fun_prop) (by fun_prop)))
  have l1 : len (V M) = M := by simp
  have l2 : len (V u → F2) = 2 ^ u := by simp
  rw [l1, Fintype.card_fin, card_univ] at t
  -- It has at most 2^(768τ + 768) gates besides C, so its advantage is at most 1/8.
  have p0 := Nat.two_pow_pos τ
  have k2 : k + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by have := le_two_pow_of_le hk; omega)
  have u2 : u + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by have := le_two_pow_of_le hu; omega)
  have a1 := raise_exponent (3 * τ + 2) (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos hk) k2)
  have a2 := raise_exponent (3 * τ + 2)
    (mul_le_two_pow_add (le_two_pow_of_le hk) (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos hu) u2))
  have a4 : 2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) ≤ 2 ^ (1 + (3 * τ + 2)) := absorb_factor 1 (c := 2) (by omega)
  have a5 := raise_exponent (4 * τ + 4) (mul_le_two_pow_add hM a4)
  have m1 : M + 1 ≤ 2 ^ (1 + τ) := absorb_factor 1 (c := 2) (by omega)
  have a6 := raise_exponent (4 * τ + 4) m1
  have a7 := raise_exponent (4 * τ + 4) (mul_le_two_pow_add m1 m1)
  rw [← sq] at a7
  have a8 : 8 * (M + 1) ^ 2 + (0 + M * (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2))) + M) + 1 ≤ 2 ^ (4 + (4 * τ + 4)) :=
    absorb_factor 4 (c := 16) (by omega)
  have o := H _ ((hC.share t).mono
      (Nat.add_le_add_left (raise_exponent (768 * τ + 768) (mul_le_two_pow_add (x := 1) hL a8)) s))
  rw [pr_law] at o
  -- On uniform samples, some key comes that close with probability at most 1/16, by a union bound over the keys.
  have hh : 2 * (8 * (b + 1)) ^ 2 * (4 + 2 ^ u + 1) ≤ M := by
    have := Nat.two_pow_pos u
    refine le_trans (Nat.mul_le_mul_left _ (show 4 + 2 ^ u + 1 ≤ 6 * 2 ^ u by omega)) (le_trans (le_of_eq ?_) big)
    ring
  have un : Rare 4 fun w : (Fin M → Fin k → V u) × V M =>
      ∃ x : V u → F2, #{i | (w.2 + AnyPredicate.labs P x w.1) i = 1} < θ :=
    Rare.prod (Q := fun (z : Fin M → Fin k → V u) (y : V M) =>
        ∃ x : V u → F2, #{i | (y + AnyPredicate.labs P x z) i = 1} < θ) fun z =>
      Rare.exists fun x => by rw [l2, hθ]; exact rare_uniform_within_threshold hh _
  -- On real samples, θ or more of the noise bits are 1 with probability at most 1/16.
  have re : Rare 4 fun ω : (Fin M → Fin k → V u) × (V u → F2) × (Fin M → Fin (b + 1)) =>
      θ ≤ #{i | nz a (ω.2.2 i) = 1} :=
    Rare.prod (Q := fun _ (q : (V u → F2) × (Fin M → Fin (b + 1))) => θ ≤ #{i | nz a (q.2 i) = 1}) fun _ =>
      Rare.prod (Q := fun _ (X : Fin M → Fin (b + 1)) => θ ≤ #{i | nz a (X i) = 1}) fun _ => by
        rw [hθ]; exact (rare_noise_reaches_threshold ab hh).of_le (by omega)
  -- So the answer is 0 with probability at most 1/16 on uniform samples, and at most 3/16 on real ones.
  have th (y : V M) : threshold 0 θ y = if θ ≤ #{i | y i = 1} then 1 else 0 := by simp [threshold]
  have lo := (abs_le.1 o).1
  have u1 := (unif ((Fin M → Fin k → V u) × V M)).pr_not
    fun w => (∏ l, threshold 0 θ (w.2 + AnyPredicate.labs P (C w l) w.1)) = 1
  have u3 : ((unif ((Fin M → Fin k → V u) × V M)).pr
      fun w => ¬(∏ l, threshold 0 θ (w.2 + AnyPredicate.labs P (C w l) w.1)) = 1) ≤ 1 / 2 ^ 4 :=
    un.mono fun w hw => Classical.byContradiction fun no => hw (Finset.prod_eq_one fun l _ => by
      rw [th, ite_eq_left (not_lt.1 fun h => no ⟨_, h⟩)])
  let Dr (ω : (Fin M → Fin k → V u) × (V u → F2) × (Fin M → Fin (b + 1))) : Prop :=
    (∏ l, threshold 0 θ (lab P a ω.1 ω.2.1 ω.2.2 + AnyPredicate.labs P (C (ω.1, lab P a ω.1 ω.2.1 ω.2.2) l) ω.1)) = 1
  have r1 := (unif _).pr_not Dr
  have r2 := (unif _).pr_or_le (fun ω => ¬Dr ω) fun ω => θ ≤ #{i | nz a (ω.2.2 i) = 1}
  -- A matching candidate disagrees with the samples just at the noise, so the answer is 0 unless the noise is large.
  refine le_trans (Law.pr_mono _ fun ω hω => ?_) (r2.trans ?_)
  · obtain ⟨l, hl⟩ := hω
    refine or_iff_not_imp_right.2 fun lt d => ?_
    have e : lab P a ω.1 ω.2.1 ω.2.2 + AnyPredicate.labs P ω.2.1 ω.1 = fun i => nz a (ω.2.2 i) :=
      funext fun i => (show ∀ p n : F2, p + n + p = n by decide) _ _
    have z :
        threshold 0 θ (lab P a ω.1 ω.2.1 ω.2.2 + AnyPredicate.labs P (C (ω.1, lab P a ω.1 ω.2.1 ω.2.2) l) ω.1) = 0 := by
      rw [hl, e, th, ite_eq_right lt]
    exact absurd ((Finset.prod_eq_zero (mem_univ l) z).symm.trans d) (by decide)
  · have lo' : -(1 / 8) ≤ (unif _).pr Dr - (unif ((Fin M → Fin k → V u) × V M)).pr
        fun w => (∏ l, threshold 0 θ (w.2 + AnyPredicate.labs P (C w l) w.1)) = 1 := lo
    unfold Rare at re
    have n16 : (1 : ℝ) / 2 ^ 4 = 1 / 16 := by norm_num
    rw [n16] at re u3
    linarith

/-- Finding the key is one way of matching its outputs. A predicate without inputs is excluded, because every candidate
would match. -/
theorem testSt : PseudorandomSamplesHideKey := ⟨768, fun k P a b u M s τ ab hu hk hM big H => by
  refine ⟨Nat.pos_of_ne_zero fun k0 => ?_, fun L _ C hL hC =>
    le_trans (Law.pr_mono _ fun ω hω => ?_) (pr_candidate_matches_outputs_le ab hu hk hM big H L C hL hC)⟩
  -- Without inputs, a constant candidate would always match.
  · subst k0
    have c := pr_candidate_matches_outputs_le ab hu hk hM big H Unit (fun _ _ _ => 0) (by simp) (IsProj.const _).hasCirc
    obtain ⟨ω, hω⟩ := exists_not_of_rare (le_trans c (by norm_num))
    exact hω ⟨(), funext fun i => congrArg P (funext fun j => j.elim0)⟩
  · obtain ⟨l, hl⟩ := hω
    exact ⟨l, congrArg (fun x => AnyPredicate.labs P x ω.1) hl⟩⟩

end NoisyParity
