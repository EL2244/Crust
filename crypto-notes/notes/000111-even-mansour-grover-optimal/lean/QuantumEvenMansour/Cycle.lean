import QuantumEvenMansour.Cycle.Gap
import QuantumEvenMansour.Cycle.Transcripts

/-! # The hybrid argument for classical queries to the cipher

This is the counterpart of Proposition 8.4 for the Q1 model (Section 13.2). -/

noncomputable section
namespace QuantumEvenMansour.Cycle
open Finset Equiv Matrix
open Fintype (card)
open scoped BigOperators
variable {X Key ι : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key] [Fintype ι] {r : ℕ}

/-- A class of families that follows any attacker through `q` queries with an error of `ε` for each, and on whose members
a query upsets the votes by at most `ε`. -/
structure Tracking (k : Key → ℕ → X) (R : Finset (Fin r)) (q : ℕ) (ε : ℝ) : Type 1 where
  /-- The members after `t` queries. -/
  Mem : (t : ℕ) → {ι : Type} → [Fintype ι] → Family Key X r ι → Prop
  start : ∀ t {ι : Type} [Fintype ι] (v : ι → ℝ), sqLen v ≤ 1 → Mem t fun _ τ _ => if τ = ∅ then v else 0
  map : ∀ {t} {ι κ : Type} [Fintype ι] [Fintype κ] {f} (M : Table X → Matrix κ ι ℝ),
    (∀ τ, IsContraction (M τ)) → Mem t f → Mem t fun K τ P => M τ *ᵥ f K τ P
  quantumStep : ∀ {t} {ι : Type} [Fintype ι] {f} (x) (φ : ι → X → ℝ), t < q → (∀ i y, |φ i y| ≤ 1) → Mem t f →
    (∃ f', Mem (t + 1) f' ∧ len (f' - fun K τ => query x φ (f K τ)) ≤ ε) ∧
      (size fun K i => queryError (k K) R (x i) (φ i) (amplitude k f K i)) ≤ ε
  classicalStep : ∀ {t} {ι κ : Type} [Fintype ι] [Fintype κ] {f : Family Key X r (ι ⊕ κ)} (x), t < q → Mem t f →
    (∃ f', Mem (t + 1) f' ∧ len (f' - fun K τ P => classicalQuery x (f K · P) τ) ≤ ε) ∧
      (size fun K (p : κ × X) => classicalError (k K) R (x p.1) p.2 (amplitude k f K (.inr p.1))) ≤ ε

variable {k : Key → ℕ → X} {R : Finset (Fin r)} {q t : ℕ} {ε : ℝ}

omit [AddCommGroup X] in
theorem len_sub_comm (f g : Family Key X r ι) : len (f - g) ≤ len (g - f) :=
  len_mono fun _ _ => sum_le_sum fun _ _ => (sqLen_sub_comm _ _).le

/-- The attacker's state stays close to a member of the class, both in the ideal world and, after the correction, in the
real world. -/
theorem Tracking.close (track : Tracking k R q ε) (odd : #R % 2 = 1) (hε : 0 ≤ ε) {ψ : Table X → (Fin r → Perm X) → ι → ℝ}
    (h : ComputableQ1 t ψ) (le : t ≤ q) :
    ∃ f, track.Mem t f ∧ len (f - fun _ => ψ) ≤ t * ε ∧ gap k R (fun _ => ψ) f ≤ 2 * t * ε := by
  have step {t : ℕ} {ι : Type} [Fintype ι] {ψ f : Family Key X r ι} (ideal : len (f - ψ) ≤ t * ε)
      (real : gap k R ψ f ≤ 2 * t * ε + ε) : (∃ f', track.Mem (t + 1) f' ∧ len (f' - f) ≤ ε) →
      ∃ f', track.Mem (t + 1) f' ∧ len (f' - ψ) ≤ (t + 1 : ℕ) * ε ∧ gap k R ψ f' ≤ 2 * (t + 1 : ℕ) * ε := by
    rintro ⟨f', mem, near⟩
    have := len_le_add (f := f' - ψ) (f' - f) (f - ψ) fun _ _ _ _ => (sub_add_sub_cancel _ _ _).symm
    have := gap_le_add_len (k := k) odd ψ f f'
    have := len_sub_comm f f'
    exact ⟨f', mem, by push_cast; linarith, by push_cast; linarith⟩
  induction h with
  | start t v hv =>
    exact ⟨_, track.start t v hv, le_of_eq_of_le (b := 0) (by simp [len]) (by positivity),
      (gap_start odd fun τ => if τ = ∅ then v else 0).trans_le (by positivity)⟩
  | map M hM _ ih =>
    obtain ⟨f, mem, ideal, real⟩ := ih le
    refine ⟨_, track.map M hM mem, (len_mono fun K P => sum_le_sum fun τ _ => ?_).trans ideal,
      (gap_map (fun _ => M) (fun _ => hM) _ f).trans real⟩
    simpa only [Pi.sub_apply, ← mulVec_sub] using hM τ _
  | query x φ hφ _ ih =>
    obtain ⟨f, mem, ideal, real⟩ := ih (by omega)
    obtain ⟨next, error⟩ := track.quantumStep x φ le hφ mem
    refine step ((len_mono fun K P => sum_le_sum fun τ _ => sum_le_sum fun i _ => ?_).trans ideal)
      ((gap_query x hφ _ f).trans (add_le_add real error)) next
    simpa only [Pi.sub_apply, query, ← mul_sub] using sq_mul_le_of_abs_le_one (hφ i _) _
  | @classical t ι κ _ _ ψ x _ ih =>
    obtain ⟨f, mem, ideal, real⟩ := ih (by omega)
    obtain ⟨next, error⟩ := track.classicalStep x le mem
    refine step ((len_mono fun K P => ?_).trans ideal) ((gap_classical x _ f).trans (add_le_add real error)) next
    simpa only [Pi.sub_apply, classicalQuery_sub] using sum_sqLen_classicalQuery_le x fun τ => f K τ P - ψ τ P

theorem Tracking.secure [Nonempty Key] (track : Tracking k R q ε) (odd : #R % 2 = 1) (hε : 0 ≤ ε)
    (small : 4 * q ^ 2 ≤ card X) : CycleSecure k r q (6 * q * ε + 2 * q ^ 2 / card X) := by
  intro ι κ _ _ ψ M h hM
  obtain ⟨f, -, ideal, real⟩ := track.close odd hε h le_rfl
  let accepted : Family Key X r κ := fun K τ P => M K *ᵥ ψ τ P
  have short (K P τ) (long : ¬(IsMatching τ ∧ #τ ≤ q)) : M K *ᵥ ψ τ P = 0 := by rw [eq_zero_of_long h P τ long, mulVec_zero]
  have hybrid : (size fun K i μ H => amplitude k accepted K i (realTranscript (k K) μ H) H) ≤ len accepted + 3 * q * ε := by
    have := size_real_le (k := k) odd accepted fun K τ P => M K *ᵥ f K τ P
    have : gap k R accepted _ ≤ _ := gap_map (fun K _ => M K) (fun K _ => hM K) (fun _ => ψ) f
    have := len_le_add (f := fun K τ P => M K *ᵥ f K τ P) (fun K τ P => M K *ᵥ (f K τ P - ψ τ P)) accepted
      fun K τ P i => by simp [accepted, mulVec_sub]
    have : (len fun K τ P => M K *ᵥ (f K τ P - ψ τ P)) ≤ len (f - fun _ => ψ) :=
      len_mono fun K P => sum_le_sum fun τ _ => hM K _
    linarith
  have le_one : len accepted ≤ 1 := Real.sqrt_le_one.2 <| expect_le univ_nonempty fun K _ =>
    expect_le univ_nonempty fun P _ => (sum_le_sum fun τ _ => hM K _).trans (sum_sqLen_le_one h P)
  have le_ideal : len accepted ≤ √(𝔼 K : Key, 𝔼 P : Fin r → Perm X, 𝔼 E : Perm X, sqLenGiven E fun τ => M K *ᵥ ψ τ P) :=
    Real.sqrt_le_sqrt (expect_le_expect fun K _ => expect_le_expect fun P _ => sum_sqLen_le_ideal (short K P))
  have half : (2 * q ^ 2 / card X : ℝ) ≤ 1 / 2 := by
    have : (4 * q ^ 2 : ℝ) ≤ card X := by exact_mod_cast small
    rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    linarith
  have real_le : √(1 - 2 * q ^ 2 / card X) * √(𝔼 K : Key, 𝔼 P : Fin r → Perm X,
        sqLenGiven (Equiv.addRight (k K r) * segment (k K) P) fun τ => M K *ᵥ ψ τ P) ≤
      size fun K i μ H => amplitude k accepted K i (realTranscript (k K) μ H) H := by
    rw [size_eq, ← Real.sqrt_mul (by linarith), mul_expect]
    refine Real.sqrt_le_sqrt (expect_le_expect fun K _ => ?_)
    rw [← expect_rounds (k K), mul_expect]
    refine expect_le_expect fun H _ => ?_
    rw [segment_rounds]
    exact real_le_sum_sqLen (k K) H (by nlinarith) (short K _)
  have nonneg : (0 : ℝ) ≤ 2 * q ^ 2 / card X := by positivity
  generalize (2 * q ^ 2 / card X : ℝ) = θ at *
  have loss : 1 ≤ (1 + θ) * √(1 - θ) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [mul_nonneg nonneg nonneg]
  have : 0 ≤ q * ε := by positivity
  refine (le_mul_of_one_le_left (Real.sqrt_nonneg _) loss).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (real_le.trans hybrid) (by linarith)).trans ?_
  linarith [mul_le_mul_of_nonneg_left le_one nonneg, mul_le_mul_of_nonneg_right half this]

end QuantumEvenMansour.Cycle
