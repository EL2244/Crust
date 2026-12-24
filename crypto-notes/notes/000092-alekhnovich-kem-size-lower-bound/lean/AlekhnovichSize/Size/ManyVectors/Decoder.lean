import AlekhnovichSize.Size.ManyVectors.Planting
import AlekhnovichSize.Size.Recipient.UniformNoise
import AlekhnovichSize.Background.Columns
import Shared.Cryptography.Noise.SearchToDecision

/-!
# The recipient is a decoder (Lemma A.11)

Stack the recipient's vectors on top of a uniform parity-check matrix, to get a taller matrix `L`. For a vector `f` of the
sender's, `L f` is a column of noise followed by a syndrome. The parties agree when these strings are real, and almost never
when they are uniform. But if `tB` errors were hard to decode in a random code of dimension about `λ / lg² λ`, the strings
would look uniform.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Filter Finset Matrix Real

variable {P : Exchange} {K : AlekhnovichKEM P} {d N : ℕ} {ε : ℝ}

/-- The tall matrix `L`. -/
def Exchange.tallMatrix (P : Exchange) : Law (Fin P.ℓA ⊕ Fin P.kB → Str P.n) :=
  Law.pi (Sum.elim (fun _ => fixedWeight P.n P.tA) fun _ => unif _)

/-- Given `L`, circuits of size `S` tell `L f` from a random string with advantage at most `ε`. -/
def Exchange.ColumnLooksUniform (P : Exchange) (S : ℕ) (ε : ℝ) : Prop :=
  (P.tallMatrix.bind fun L => (fixedWeight P.n P.tB).map fun f => (L, of L *ᵥ f)) ≈[S, ε] P.tallMatrix.prod (unif _)

/-- **Step 1.** If `L f` looks uniform, then the parties agree hardly more often than they do under uniform noise. -/
theorem AlekhnovichKEM.Fits.success_le (fits : K.Fits N) (h : P.ColumnLooksUniform (N ^ 6) ε) :
    1 - K.failure ≤ (P.recipientErrors.prod (unif _)).ex K.blindAgreement + 4 * (P.ℓB * ε) := by
  have height : P.ℓA + P.kB ≤ N := le_trans (by have := fits.admissible.vectors; unfold Exchange.n; omega) fits.length
  have all := indist_columns (ρ := fun _ : Fin P.ℓB => fixedWeight P.n P.tB) (μ := P.tallMatrix) (f := fun L f => of L *ᵥ f)
    (fun _ => h) (fun f => (ringCirc_F2.mulVec (isProj_of.hasCirc (s := 0)) ((IsProj.const f).hasCirc (s := 0))).mono
      (by simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 2 height) fits.length)) fits.hybrid_size
  -- Cut the matrix and the columns into their upper and lower parts.
  let cut (p : (Fin P.ℓA ⊕ Fin P.kB → Str P.n) × (Fin P.ℓB → Fin P.ℓA ⊕ Fin P.kB → F2)) :=
    ((fun i => p.1 (.inl i), fun j i => p.2 j (.inl i)), of fun i => p.1 (.inr i), fun j i => p.2 j (.inr i))
  have wiring : IsProj cut := .prodMk (by fun_prop) (.prodMk (isProj_of.comp (by fun_prop)) (by fun_prop))
  have stack : P.tallMatrix = P.recipientErrors.bind fun e => law fun H : Matrix (Fin P.kB) (Fin P.n) F2 => Sum.elim e H :=
    (Law.pi_sumElim _).trans (congrArg (fun ν : Law (Fin P.kB → Str P.n) => P.recipientErrors.bind fun e => ν.map (Sum.elim e))
      (unif_fun ..).symm)
  have halves : (law fun (p : P.Table × (Fin P.ℓB → Str P.kB)) j => Sum.elim (p.1 j) (p.2 j)) = unif _ :=
    Noise.law_additive (fun _ _ => by ext j (i | i) <;> rfl) fun c =>
      ⟨(fun j i => c j (.inl i), fun j i => c j (.inr i)), by ext j (i | i) <;> rfl⟩
  rw [← K.ex_agreement]
  refine fits.agreement_le (ρ := P.recipientErrors.prod P.senderErrors) (z := fun w => (w.1, P.noise w.1 w.2)) (f := Prod.snd)
    ((((Indist.of_eq ?real).trans (all.map_proj wiring)).trans (.of_eq ?ideal)).mono le_rfl (by simp))
  case real =>
    rw [stack]
    exact Law.bind_comm P.recipientErrors P.senderErrors fun e f =>
      law fun H : Matrix (Fin P.kB) (Fin P.n) F2 => ((e, P.noise e f), H, fun j => H *ᵥ f j)
  case ideal =>
    rw [stack, ← unif_fun, ← halves]
    refine Law.ext' fun φ => ?_
    simp only [Law.ex_map, Law.ex_prod, Law.ex_bind, ex_law, ex_unif_pair]
    exact Law.ex_congr _ fun e => Law.ex_comm ..

/-- **Steps 2 and 3.** If noisy codewords of a random code of small dimension `d` look uniform, then so does `L f`. -/
theorem Exchange.Admissible.columnLooksUniform (h : P.Admissible) {S : ℕ}
    (hard : (decoding P.n d P.tB).DecisionHard (S + 42 * P.n ^ 6) ε) (spread : 2 * d ≤ (P.tA * P.kB / P.n : ℝ))
    (room : 4 * d ≤ P.kA) : P.ColumnLooksUniform S (ε + 4 * (P.n * ((P.n + 2) / 2 ^ d))) := by
  have ⟨weight, _⟩ := h.weights
  have ⟨few, _⟩ := h.vectors
  have n_eq : P.n = P.kA + P.kB := rfl
  have n0 : (0 : ℝ) < P.n := by exact_mod_cast h.n_pos
  have ones : 2 * d ≤ P.tA := by
    have : (P.tA * P.kB / P.n : ℝ) ≤ P.tA := (div_le_iff₀ n0).2 (by gcongr; omega)
    exact_mod_cast spread.trans this
  obtain ⟨sparse, hsparse⟩ := Flat.exists_sample_eq_fixedWeight (show 2 * P.tA ≤ P.n by omega)
  obtain ⟨dense, hdense⟩ := sparse.nonempty.elim Flat.exists_sample_eq_unif
  let κ : Fin P.ℓA ⊕ Fin P.kB → Law (Flat P.n P.tA) := Sum.elim (fun _ => sparse) fun _ => dense
  have rows : P.tallMatrix = Planting.rows κ := congrArg Law.pi (by ext1 (i | i); exacts [hsparse.symm, hdense.symm])
  have height : Fintype.card (Fin P.ℓA ⊕ Fin P.kB) ≤ P.n := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  -- The sparse rows are drawn first. Each row has a chance of about `4^(-d)` to depend on the earlier ones.
  have aborts := Planting.pr_aborts_le κ (d := d) (ε := (P.n + 1) / 2 ^ (2 * d)) (Sum.elim 0 1) <| by
    rintro (i | i) V small <;> rw [card_filter, Fintype.sum_sum_type] at small <;> simp at small
    · refine hsparse.symm ▸ (pr_fixedWeight_mem_le (φ := .id) (V := V) (s := P.kB) (t := P.tA) Function.surjective_id
        (by simp; omega) (by omega)).trans ?_
      rw [Real.exp_neg, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans ?_ (exp_le_exp.2 spread))
      calc (2 : ℝ) ^ (2 * d) ≤ exp 1 ^ (2 * d) := by gcongr; linarith [add_one_le_exp (1 : ℝ)]
        _ = _ := by rw [← exp_nat_mul]; simp
    · refine le_trans (le_of_eq ?_) ((pr_bernoulli_mem_le (φ := .id) (V := V) (s := 2 * d) Function.surjective_id
        (by simp; omega) (by norm_num) le_rfl).trans ?_)
      · rw [bernoulli_half, ← hdense]; rfl
      · rw [sub_half, div_pow, one_pow]; gcongr; linarith
  rw [Exchange.ColumnLooksUniform, rows]
  refine Planting.pseudorandom (aborts.trans ?_) hard (by omega) (by omega) ?_
  · calc _ ≤ (P.n * (2 ^ d / 2 ^ (2 * d) + 2 ^ d * ((P.n + 1) / 2 ^ (2 * d))) : ℝ) := by gcongr; norm_num
      _ = _ := by rw [two_mul, pow_add]; field_simp; ring
  · calc _ ≤ S + P.n * (40 * P.n ^ 5 + 2 * P.n ^ 5) := by gcongr; exact Nat.le_self_pow (by omega) _
      _ = _ := by ring

/-- The dimension `d = ⌊λ / lg² λ⌋` of the code. -/
def smallDimension (lam : ℕ) : ℕ := ⌊lam / logb 2 lam ^ 2⌋₊

/-- **Lemma A.11.** If the KEM works, then a circuit of polynomial size decodes `tB` errors in a random code of length `n` and
dimension `d`, with probability `1 / poly`. -/
theorem eventually_decodes (c : ℕ) : ∃ a, ∀ᶠ lam : ℕ in atTop, ∀ (P : Exchange) (K : AlekhnovichKEM P), K.Achieves lam c →
    K.failure ≤ 1 / 2 → ¬(decoding P.n (smallDimension lam) P.tB).SearchHard (lam ^ a) (1 / (lam ^ a : ℕ)) := by
  refine ⟨(10 * c + 1) * 7 * 23, ?_⟩
  filter_upwards [eventually_sound c, eventually_spread c 4, eventually_blind_uniform_noise c, eventually_ge_atTop 1000,
    show ∀ᶠ lam : ℕ in atTop, 8 * (lam : ℝ) ^ c / 2 ^ lam ≤ 1 / 4 by growth,
    show ∀ᶠ lam : ℕ in atTop,
      (lam : ℝ) ^ c * ((lam : ℝ) ^ c * (((lam : ℝ) ^ c + 2) / 2 ^ smallDimension lam)) ≤ 1 / 1000 by growth]
    with lam sound spread uniformNoise large rare abort P K h works search
  have fits := h.fits large
  rw [pow_mul, pow_mul, Nat.cast_pow] at search
  generalize lam ^ (10 * c + 1) = N at fits search
  have floor : (smallDimension lam : ℝ) ≤ lam / logb 2 lam ^ 2 := Nat.floor_le (by positivity)
  generalize smallDimension lam = d at floor search abort
  obtain ⟨spreadA, spreadB⟩ := spread P (sound P K h)
  obtain ⟨-, ℓB, kA, -⟩ := h.admissible.le_n
  have room : 4 * d ≤ P.kA := by
    have : (P.tB * P.kA / P.n : ℝ) ≤ P.kA :=
      (div_le_iff₀' (by exact_mod_cast h.admissible.n_pos)).2 (by gcongr; linarith [h.admissible.weights.2])
    exact_mod_cast show (4 * d : ℝ) ≤ P.kA by linarith
  have big := fits.large
  have length := fits.length
  have le : N ≤ N ^ 7 := Nat.le_self_pow (by omega) N
  have decision : (decoding P.n d P.tB).DecisionHard (N ^ 6 + 42 * P.n ^ 6) (1 / (N ^ 6 : ℕ)) :=
    Indist.mono (search.decision (by omega) (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega))
      (by linarith [Nat.pow_le_pow_left length 6, Nat.mul_le_mul_right (N ^ 6) big])
      (one_div_le_one_div_of_le (by exact_mod_cast Nat.pow_pos (by omega))
        (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega))))
  have seldom := fits.success_le (h.admissible.columnLooksUniform decision (by linarith [d.cast_nonneg (α := ℝ)]) room)
  have blind : (P.recipientErrors.prod (unif _)).ex K.blindAgreement ≤ 1 / 4 :=
    P.recipientErrors.ex_le_const fun e => (uniformNoise P K h e).trans rare
  have hybrid := fits.hybrid_loss
  rw [Fintype.card_fin] at hybrid
  have n_le : (P.n : ℝ) ≤ (lam : ℝ) ^ c := by exact_mod_cast h.length
  have ℓ_le : (P.ℓB : ℝ) ≤ (lam : ℝ) ^ c := (Nat.cast_le.2 ℓB).trans n_le
  have abort : (P.ℓB * (P.n * ((P.n + 2) / 2 ^ d)) : ℝ) ≤ 1 / 1000 := le_trans (by gcongr) abort
  linarith

end AlekhnovichSize
