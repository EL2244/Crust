import PlantedClique.Security.Simulators

/-!
# A null run, seen from Bob's side (Steps 1 and 2 in the proof of Proposition 11.8)

In a null run the first two messages do not depend on Alice's secret. So her first round is nearly uniform whatever she
has heard, and the rounds might as well ignore Bob's reply. The reply itself can be made by anyone from signs that carry
his signal, with a linear map that is read off Alice's first message. So Bob's signal enters a null run in the same way
as Alice's enters a real one.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Complexity Finset Matrix
open scoped Kronecker

variable (L : Params) {t : ℕ} {ψ : L.Cell → ℝ} {θ : ℝ}

/-! ## The rounds may ignore the reply -/

/-- What Eve sees after the message `B`, if the speaker's secret is uniform and the listener's is `y`: the rounds, and
the secret that is revealed at the end. -/
def roundsAfter (B : L.Message t) (y : L.Secret t) : Law (Turns L.Message t × L.Secret 1) :=
  ((unif (L.Secret (t + 1))).bind fun x => takeTurns L.speak t (B, x, y)).map fun (rounds, _, last, _) => (rounds, last)

/-- By Lemma 9.4(b), this hardly depends on that message. -/
theorem roundsAfter_close (pos : t ≠ 0) (ht : t ≤ L.R) (B B' : L.Message t) (y : L.Secret t) :
    Close (1 / L.m ^ 60 + 1 / L.m ^ 60) (L.roundsAfter B y) (L.roundsAfter B' y) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have first_round := (L.speak_nearly_uniform ht B).trans (L.speak_nearly_uniform ht B').symm
  refine .map ?_ _
  simp only [takeTurns_succ]
  exact first_round.bind_left _

/-! ## Anyone can make the reply -/

/-- The map Ξ ↦ Ξ Yᵀ / (ν m), which takes the means ρ d (θ ψ)ᵀ to `ν` times those of Bob's reply. -/
def replyMap (Y : Matrix (L.Dim (L.R + 1)) L.Cell ℝ) : Matrix (L.Dim L.R × L.Dim (L.R + 1)) (L.Dim L.R × L.Cell) ℝ :=
  (1 : Matrix (L.Dim L.R) (L.Dim L.R) ℝ) ⊗ₖ (((L.ν : ℝ) * L.m)⁻¹ • Y)

theorem replyMap_mulVec (Y : Matrix (L.Dim (L.R + 1)) L.Cell ℝ) (d : L.Dim L.R → ℝ) (q) :
    (L.replyMap Y *ᵥ (L.ρ • outer d (θ • ψ))) q = θ * L.ρ * d q.1 * ((Y *ᵥ ψ) q.2 / (L.ν * L.m)) := by
  simp only [replyMap, mulVec, dotProduct, Fintype.sum_prod_type_right (α₁ := L.Dim L.R), kroneckerMap_apply,
    Matrix.one_apply, ite_mul, zero_mul, Fintype.sum_ite_eq, sum_div, mul_sum]
  exact sum_congr rfl fun c _ => by simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, outer]; ring

/-- Lemma 13.7, for the signs Sg_K(u). -/
theorem close_applyLinear_spread {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {A : Matrix I J ℝ} {u : J → ℝ}
    (few : |(Fintype.card I + Fintype.card J : ℝ)| ≤ L.m ^ 5) (short : A.opNorm ≤ 1) (small : ∀ j, |u j| ≤ 1)
    (unclipped : ∀ i, |(A *ᵥ u) i| ≤ 1) :
    Close (1 / L.m ^ 60) ((spread L.K u).bind (applyLinear L.ν A)) (signs fun i => (A *ᵥ u) i / L.ν) := by
  have : NeZero L.K := ⟨L.K_pos.ne'⟩
  have even := SpreadsOut.evenly L.K_pos small
  refine (applyLinear_close (ν := L.ν) short (by linarith [L.ν_large]) le_rfl even.le_one even.light even.sum
    fun i => by linarith [unclipped i, L.ν_large]).mono ?_
  rw [Fintype.card_fin, Nat.cast_add]
  crude [few, L.abs_exp_le_tiny]

/-- If Alice's matrix `Y` and Bob's vector `d` are not unusually large, then applying `replyMap` to signs that carry
his signal gives nearly his reply. -/
theorem reply_close (typical : L.Typical 0 ψ θ) {Y : Matrix (L.Dim (L.R + 1)) L.Cell ℝ} (short : Y.opNorm ≤ L.ν * L.m)
    {d : L.Dim L.R → ℝ} (modest : L.Modest d) :
    Close (1 / L.m ^ 60) (L.reply θ d (Y *ᵥ ψ)) ((L.carry d (θ • ψ)).bind (applyLinear L.ν (L.replyMap Y))) := by
  have contraction : (L.replyMap Y).opNorm ≤ 1 := (opNorm_one_kronecker_le _).trans <| by
    rwa [opNorm_real_smul, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]
  -- Row `i` of the means is θ ρ dᵢ times a vector of length at most `s`, both before and after the map is applied.
  have small (i) {x : ℝ} (le : |x| ≤ L.s) : |θ * L.ρ * d i * x| ≤ 1 := by
    have : |d i| ≤ L.n ^ 6 := (modest i).trans (by exact_mod_cast L.ℓ_le_n.trans (Nat.le_self_pow (by norm_num) _))
    calc _ = |θ| * L.ρ * |d i| * |x| := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos L.ρ_pos]
      _ ≤ 1 * L.ρ * L.n ^ 6 * L.s := by gcongr; exact typical.strength
      _ ≤ 1 := by linarith [L.ρ_mul_s_le]
  have before (q) : |(L.ρ • outer d (θ • ψ)) q| ≤ 1 :=
    calc _ = |θ * L.ρ * d q.1 * ψ q.2| := congrArg _ (by simp only [Pi.smul_apply, smul_eq_mul, outer]; ring)
      _ ≤ 1 := small q.1 ((typical.bob q.2).trans (Nat.one_le_cast.2 L.s_pos))
  have after (q) : |(L.replyMap Y *ᵥ (L.ρ • outer d (θ • ψ))) q| ≤ 1 := by
    have length : l2Norm ψ = L.s := (l2Norm_eq_iff L.s.cast_nonneg).2 (by simpa [dotProduct, sq] using typical.length)
    rw [replyMap_mulVec]
    refine small q.1 ?_
    rw [abs_div, abs_of_pos (a := (L.ν : ℝ) * L.m) (by positivity), div_le_iff₀' (by positivity), ← length]
    exact (abs_apply_le_l2Norm _ q.2).trans (l2Norm_mulVec_le_of_opNorm_le short ψ)
  -- So Lemma 13.7 applies, and the law that it approximates is exactly the reply.
  have means : L.reply θ d (Y *ᵥ ψ) = signs fun q => (L.replyMap Y *ᵥ (L.ρ • outer d (θ • ψ))) q / L.ν :=
    congrArg signs (funext fun q => by rw [replyMap_mulVec, Pi.smul_apply, smul_eq_mul, outer, replyScale]; field_simp)
  rw [means]
  exact (L.close_applyLinear_spread (by crude) contraction before after).symm

/-- The paper's Φ. It imitates Bob's reply to `Y`, given signs that carry his signal. -/
def imitateReply (Y : L.First) : (L.Slot L.R → Bool) → Law (L.Message L.R) :=
  applyLinear L.ν (L.replyMap (mat (rowSum Y)))

omit L in
/-- It is a circuit whose size has an absolute exponent. -/
theorem randomCirc_imitateReply : ∃ c : ℕ, ∀ (L : Params) Y, RandomCirc (L.m ^ c) (L.imitateReply Y) := by
  obtain ⟨c, circuit⟩ := randomCirc_applyLinear
  refine ⟨201 * c, fun L Y => ?_⟩
  have few {N : ℕ} (le : (N : ℝ) ≤ L.m ^ 201) : N ≤ L.m ^ 201 := by exact_mod_cast le
  rw [pow_mul]
  exact circuit _ _ _ _ (L.two_le_m_pow (by norm_num)) (few (by crude)) (few (by crude)) (few (by crude)) _ _

/-! ## The transcript of an edge -/

/-- Alice's first message in a null run. -/
def nullFirst : Law L.First := (noise L.K _).bind (spread L.K')

theorem first_null (c : L.Dim (L.R + 1) → ℝ) : L.first c 0 = L.nullFirst := by
  simp only [first, nullFirst, show outer c (0 : L.Cell → ℝ) = 0 from funext fun _ => mul_zero _, smul_zero, zero_add]

/-- That message is a noisy copy of noise, so its matrix almost never has a large norm. -/
theorem pr_nullFirst_long : (L.nullFirst.pr fun Y => L.ν * L.m < (mat (rowSum Y)).opNorm) ≤ L.tiny := by
  have concentrated := (around_noise (K := L.K) (I := L.Dim (L.R + 1) × L.Cell)).bind fun _ mem =>
    around_noisyCopy (K := L.K') fun i => (abs_le_of_mem_noise mem i).trans (by crude)
  have long := L.pr_noise_opNorm_gt (N := L.m ^ 2) concentrated (by norm_num) (by simp [n_pow_R_add_one]) (by simp [sq])
  simpa only [nullFirst, noisyCopy, Law.pr_bind, Law.pr_map, Nat.cast_pow, Real.sqrt_sq L.m.cast_nonneg] using long

/-- In a null run, Alice can wait until the rounds begin before she draws her secret. -/
theorem transcript_null (ψ : L.Cell → ℝ) (θ : ℝ) : L.transcript 0 ψ θ =
    (L.fresh L.R).bind fun (y, d) => L.nullFirst.bind fun Y =>
      (L.reply θ d (mat (rowSum Y) *ᵥ ψ)).bind fun X => (L.roundsAfter X y).map (Y, X, ·) := by
  ext F
  simp only [transcript, edge, opening, finish, roundsAfter, first_null, ← L.fresh_map_fst, Law.ex_bind, Law.ex_map,
    Law.ex_const, (L.fresh (L.R + 1)).ex_comm]

/-- The same with two changes. The reply is imitated from signs that carry the signal `ψ`, and the rounds follow a fixed
message in its place. -/
def detachedTranscript (ψ : L.Cell → ℝ) : Law L.View :=
  (L.fresh L.R).bind fun (y, d) => L.nullFirst.bind fun Y =>
    ((L.carry d ψ).bind (L.imitateReply Y)).bind fun X => (L.roundsAfter (fun _ => true) y).map (Y, X, ·)

/-- **Step 1.** These changes hardly matter. -/
theorem null_close_detached (typical : L.Typical 0 ψ θ) :
    Close (1 / (L.m : ℝ) ^ 55) (L.transcript 0 ψ θ) (L.detachedTranscript (θ • ψ)) := by
  -- Bob's vector is almost always modest, and Alice's matrix almost never has a large norm.
  have rarely_immodest : 1 / (L.m : ℝ) ^ 58 + (L.fresh L.R).pr (¬ L.Modest ·.2) ≤ 1 / L.m ^ 55 :=
    (add_le_add le_rfl (L.pr_copy_not_modest L.R.le_succ)).trans (by crude)
  have rarely_long :
      1 / (L.m : ℝ) ^ 59 + L.nullFirst.pr (fun Y => L.ν * L.m < (mat (rowSum Y)).opNorm) ≤ 1 / L.m ^ 58 :=
    (add_le_add le_rfl L.pr_nullFirst_long).trans (by crude)
  rw [transcript_null]
  refine (Close.bind_of_bad (L.fresh L.R) (by positivity) fun (y, d) modest => ?_).mono rarely_immodest
  refine (Close.bind_of_bad L.nullFirst (by positivity) fun Y short => ?_).mono rarely_long
  -- Apart from these exceptions, we may change first the reply, and then the rounds.
  have reply := L.reply_close typical (not_lt.1 short) (not_not.1 modest)
  have rounds (X) := L.roundsAfter_close (by have := L.R_add_one; omega) le_rfl X (fun _ => true) y
  exact (reply.bind_bind fun X => (rounds X).map (Y, X, ·)).mono (by crude)

omit L in
/-- **Step 2.** After these changes, an edge can be simulated from the signs that carry Bob's signal. -/
theorem detached_simulable : ∃ c : ℕ, ∀ L : Params, L.Simulable L.R (L.m ^ c) L.detachedTranscript := by
  obtain ⟨c, imitate⟩ := randomCirc_imitateReply
  refine ⟨c + 1, fun L => ?_⟩
  -- Reveal all of the transcript but the reply. That leaves Bob's vector tame.
  let reveal (y : L.Secret L.R) := L.nullFirst.bind fun Y => (L.roundsAfter (fun _ => true) y).map (Y, ·)
  have rounds : L.LeavesTame (L.roundsAfter (t := L.R) fun _ => true) :=
    (LeavesTame.mix (unif _) (L.rounds_leave_tame le_rfl fun _ => true).2).map _
  have tame : L.LeavesTame reveal := .mix _ fun _ => rounds.map _
  -- A circuit fills in the reply from the signs X₀ that carry his signal.
  let write (seen : L.First × _) (X₀ : L.Slot L.R → Bool) : Law L.View :=
    (L.imitateReply seen.1 X₀).map (seen.1, ·, seen.2)
  have circuit (seen) : RandomCirc (L.m ^ (c + 1)) (write seen) :=
    ((imitate L seen.1).map (localCirc_wires (by fun_prop))).mono (by have := L.size_le c; omega)
  -- This is our transcript, with the draws in another order.
  refine (tame.simulable L.R.le_succ circuit).congr fun ψ => Law.ext' fun F => ?_
  simp only [reveal, write, detachedTranscript, withCopy, Law.ex_bind, Law.ex_map, (L.roundsAfter _ _).ex_comm]

end PlantedClique.Params
