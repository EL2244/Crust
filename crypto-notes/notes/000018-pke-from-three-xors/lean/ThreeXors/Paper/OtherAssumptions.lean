import ThreeXors.Paper.Translation.Assumptions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.AnyStretch

/-! # One-wayness gives the other assumptions

Theorem 11.3 asks for a small advantage ε, and would say nothing if that made its assumptions false. They follow, for
every ε > 0, from the one-wayness of Goldreich's function (Corollaries 15.5(a) and 16.7). The reductions are in
`ThreeObjects`. This file translates their conclusions back into the terms of the statements. -/

noncomputable section
namespace ThreeXors.Paper
open Filter Complexity Cryptography Bridges

/-! ## From powers of two back to levels -/

/-- For all large n = 2^u, the claim holds up to every allowed size. -/
def UpTo (allowed : ℕ → ℕ → Prop) (claim : ∀ (n : ℕ) [NeZero n] (S : ℕ), Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, allowed u j → ∀ S, 0 < S → S ≤ 2 ^ j → claim (2 ^ u) S

variable {claim : ∀ (n : ℕ) [NeZero n] (S : ℕ), Prop} {allowed : ℕ → ℕ → Prop}

theorem UpTo.atSize (h : UpTo allowed claim) {size : ℕ → ℕ} {N' : ℕ}
    (small : ∀ u ≥ N', 0 < size (2 ^ u) ∧ ∃ j, allowed u j ∧ size (2 ^ u) ≤ 2 ^ j) :
    AtPowersOfTwo (AtSize size) claim := by
  obtain ⟨N, h⟩ := h
  refine (eventually_ge_atTop (2 ^ (N + N'))).mono ?_
  rintro _ large u rfl
  replace large := (Nat.pow_le_pow_iff_right one_lt_two).1 large
  obtain ⟨pos, j, allowed, le⟩ := small u (by omega)
  exact h u (by omega) j allowed _ pos le

theorem UpTo.polynomially (h : ∀ a, UpTo (polynomialSize a) claim) : AtPowersOfTwo Polynomially claim := fun a =>
  (h a).atSize (N' := 0) fun u _ => ⟨by positivity, a * u, le_rfl (a := a * u), (pow_mul' 2 a u).ge⟩

theorem UpTo.subexponentially {s : ℕ} (h : UpTo (subexponentialSize s) claim) (hs : 0 < s) :
    AtPowersOfTwo Subexponentially claim := by
  refine ⟨1 / (2 * s), by positivity, h.atSize (N' := s) fun u large =>
    ⟨Nat.two_pow_pos _, 2 ^ (u / s), Nat.le_refl _, Nat.pow_le_pow_right two_pos (Nat.floor_le_of_le ?_)⟩⟩
  have half : u ≤ u / s * (2 * s) := by nlinarith [Nat.lt_mul_div_succ u hs, Nat.div_pos large hs]
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg 2), ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  exact_mod_cast half

/-! ## From strings back to tuples and descriptions -/

theorem pseudorandom_of_strings {p n m S S' e : ℕ} {ε : ℝ} {F : Str p → Str n → Str m} (h : InFull.IsPseudorandom F S e)
    (smaller : S' ≤ S) (le : 1 / e ≤ ε) : circuits.Pseudorandom F S' ε := by
  intro D hD
  let A (y : Fin p ⊕ Fin m → F2) := D (y ∘ .inl, y ∘ .inr)
  have size : HasCirc A S := (hD.mono smaller).comp_proj (by fun_prop)
  refine le_of_eq_of_le (congrArg₂ (|· - ·|) ?_ ?_)
    (((close_iff ..).1 (h _ ((hasCircuit_unit_iff A).2 size))).trans le)
  · exact (((describes_bits p).pairs_unif (describes_bits n)).prob_eq fun q => D (q.1, F q.1 q.2) = 1).symm
  · exact (((describes_bits p).pairs_unif (describes_bits m)).prob_eq (D · = 1)).symm

/-- The tuples can be read off the string without a gate. -/
theorem exists_tuples (u m k : ℕ) : ∃ tuples : Str (m * (k * (2 ^ u).log2)) ≃ Tuples (2 ^ u) m k, IsProj tuples ∧
    ∀ (P : Str k → F2) w, localFunction P (tuples w) = InFull.goldreich P u m w := by
  let string := Equiv.ofBijective _ (tupleString_bijective (m := m) (k := k) (two_pow_log2 u))
  refine ⟨string.symm, ?_, fun P => string.surjective.forall.2 fun T => ?_⟩
  · refine (selects_of_surjective (isProj_tupleString (two_pow_log2 u)) string.surjective).isProj_inverse ?_
      string.apply_symm_apply
    simp [Nat.clog_pow]
  · rw [string.symm_apply_apply]
    exact (funext (listOutputs_tupleString (two_pow_log2 u) P T)).symm

section
variable {k d e : ℕ} {P : Str k → F2} {ε : ℝ} (h : InFull.GoldreichIsPseudorandom P d e allowed) (le : 1 / e ≤ ε)
include h le

theorem goldreich_of_strings :
    UpTo allowed fun n _ S => circuits.Pseudorandom (K := Tuples n (outputs d n) k) (localFunction P) S ε := by
  refine h.imp fun N h u large j allowed S _ smaller => ?_
  obtain ⟨tuples, proj, same⟩ := exists_tuples u (2 ^ (u + u / d)) k
  beta_reduce
  rw [outputs_two_pow, pseudorandom_iff_of_uniform (law_bijective tuples.bijective) (same P)]
  exact fun D hD => pseudorandom_of_strings (h u large j allowed) smaller le (fun q => D (tuples q.1, q.2))
    (hD.comp_proj ((proj.comp IsProj.id.fst).prodMk IsProj.id.snd))

theorem generators_of_strings : UpTo allowed fun n _ S => ∃ (p : ℕ) (F : Str p → LocalMap k n (outputs d n)),
    HasCirc F (n ^ 0) ∧ circuits.Pseudorandom (fun w => (F w).run) S ε := by
  refine h.imp fun N h u large j allowed S _ smaller => ?_
  obtain ⟨tuples, proj, same⟩ := exists_tuples u (2 ^ (u + u / d)) k
  beta_reduce
  rw [outputs_two_pow]
  refine ⟨_, fun w i => (tuples w i, P), (IsProj.pi fun i => ((IsProj.apply i).comp proj).prodMk (.const P)).hasCirc, ?_⟩
  exact (pseudorandom_iff_of_uniform law_id (same P)).2 (pseudorandom_of_strings (h u large j allowed) smaller le)

end

theorem hintProblem_of_strings {ℓ : ℕ → ℕ} (h : ∃ N, ∀ u ≥ N, ¬InFull.HintHasSolver (2 ^ u) ((2 ^ u) ^ 3) (2 ^ ℓ u)) :
    UpTo (fun u j => j ≤ ℓ u) fun n _ S => ∀ A, circuits.Computes A S →
      ∃ (g : Description n (n ^ 3) (n * n)) (x : Str n),
        ((law (hintInstance g x)).bind A).pr (· = x 0) < 1 / 2 + 1 / S := by
  refine h.imp fun N h u large j allowed S pos smaller A ⟨r, C, size, same⟩ => ?_
  obtain rfl : A = _ := funext same
  replace smaller : S ≤ 2 ^ ℓ u := smaller.trans (Nat.pow_le_pow_right two_pos allowed)
  by_contra! solves
  refine h u large ⟨r, fun i y _ => C i (ofHintString y), fun i =>
    (hasCircuit_unit_iff _).2 (((size i).comp_proj isProj_ofHintString).mono smaller), fun (y : Str _) (x : Str _) => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g : Description _ _ _, g.flatten = y := ⟨_, Description.flatten_ofString y⟩
  have first : nth (k := 2 ^ u) x 0 = x 0 := dite_eq_left (Nat.two_pow_pos u)
  refine (Rat.cast_le (K := ℝ)).1 (le_trans ?_ ((solves g x).trans_eq (.symm ?_)))
  · push_cast
    gcongr
    exact_mod_cast smaller
  refine (((describes_finRange (r + 1)).pairs (((describes_bits _).tuples_unif 2).tuples_unif _)).prob_eq _).trans <|
    (Law.pr_prod' ..).trans <| congrArg (unif (Fin _ → F2 → Str _)).ex <| funext fun z =>
      Law.pr_congr (unif (Fin (r + 1))) fun i => iff_of_eq (congrArg₂ (C i · = ·) ?_ first)
  exact (congrArg ofHintString (hintString_hintInstance g x z).symm).trans (ofHintString_hintString _)

/-! ## The corollaries -/

/-- In both cases, one-wayness gives all the assumptions of Theorem 11.3, for every constant advantage. This is
Corollaries 15.5(a) and 16.7, without their values for the new predicate, the stretch and the exponents. -/
theorem one_wayness_gives_other_assumptions {k : ℕ} {P : Str k → F2} {m : ℕ → ℕ} (balanced : IsBalanced P)
    (stretch : HasPolynomialStretch m) :
    ∃ (k' d : ℕ) (P' : Str k' → F2), 0 < d ∧ ∀ ε > 0, ∀ L ∈ ({Polynomially, Subexponentially} : Set Level),
      HardToInvert P m L → circuits.GoldreichIsPseudorandom P' (outputs d) ε L ∧
        circuits.LocalGeneratorsExist k' (outputs d) ε L ∧ circuits.HintProblemIsHard L := by
  obtain ⟨k', d, (P' : Str k' → F2), hd, pseudorandom⟩ :=
    InFull.pseudorandom_of_one_way ((isBalanced_iff P).2 balanced) stretch.at_powers_of_two
  have hints := AnyPredicate.pseudorandom_gives_hint k' d P' hd
  refine ⟨k', d, P', hd, fun ε hε => ?_⟩
  obtain ⟨e, he, le⟩ : ∃ e : ℕ, 0 < e ∧ 1 / e ≤ ε :=
    let ⟨e, lt⟩ := exists_nat_one_div_lt hε
    ⟨e + 1, e.succ_pos, mod_cast lt.le⟩
  rintro _ (rfl | rfl) hard
  · have secure e he := (pseudorandom e he).1 fun a => HardToInvert.on_strings (above_polynomialSize hard a)
    refine ⟨UpTo.polynomially fun a => goldreich_of_strings (secure e he a) le,
      ⟨0, UpTo.polynomially fun a => generators_of_strings (secure e he a) le⟩,
      UpTo.polynomially fun a => hintProblem_of_strings (ℓ := (a * ·)) (hints.1 (secure 4 four_pos) a)⟩
  · obtain ⟨s, hs, hard⟩ := above_subexponentialSize hard
    have secure e he := (pseudorandom e he).2 s hs (HardToInvert.on_strings hard)
    obtain ⟨r, hr, hints⟩ := hints.2 (2 * s) (by omega) (secure 4 four_pos)
    exact ⟨(goldreich_of_strings (secure e he) le).subexponentially (by omega),
      ⟨0, (generators_of_strings (secure e he) le).subexponentially (by omega)⟩,
      UpTo.subexponentially (hintProblem_of_strings (ℓ := fun u => 2 ^ (u / r)) hints) hr⟩

end ThreeXors.Paper
