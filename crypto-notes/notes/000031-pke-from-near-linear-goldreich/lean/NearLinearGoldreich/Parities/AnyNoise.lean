import NearLinearGoldreich.Parities.Chance

/-! # Most noise strings will do (Lemma 7.2, for Step 3 of Lemma 7.1)

The predictor may work only for a tiny fraction ρ of all noise strings, and we are stuck with the one we were given. For
at least half of the given strings, adding fresh noise of bias at most 1/4 leads into that fraction with probability ρ²/2.

The reason is reverse hypercontractivity, inequality (7.1). At this bias it is a sum of squares for one bit, where the
paper computes with variances, and follows by induction for many. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Recovery
open Finset Function Pke

variable {I N N' : Type} [Fintype I] [Finite N] [Nonempty N] [Finite N'] [Nonempty N'] {ν : N → F2} {f : N' → F2}

/-- A bit and its sum with strong noise are independent with probability 1/2. -/
theorem half_independent (strong : |bias f| ≤ 1 / 4) {H : F2 → F2 → ℝ} (nonneg : ∀ x y, 0 ≤ H x y) :
    ((unif N).ex fun c => (unif (N × N')).ex fun d => H (ν c) (ν d.1 + f d.2)) ≤
      2 * (unif (N × N')).ex fun d => H (ν d.1) (ν d.1 + f d.2) := by
  obtain ⟨low, high⟩ := abs_le.1 strong
  have bounds (x y : F2) : 3 / 8 * (H x 0 + H x 1) ≤ ((unif N').ex fun c => H x (y + f c)) ∧
      ((unif N').ex fun c => H x (y + f c)) ≤ 5 / 8 * (H x 0 + H x 1) := by
    have a (y) := mul_le_mul_of_nonneg_right low (nonneg x y)
    have b (y) := mul_le_mul_of_nonneg_right high (nonneg x y)
    rw [ex_bit f fun z => H x (y + z), add_zero]
    rcases F2.eq_zero_or_one y with rfl | rfl
    · rw [zero_add]; constructor <;> linarith [a 0, a 1, b 0, b 1]
    · rw [CharTwo.add_self_eq_zero (1 : F2)]; constructor <;> linarith [a 0, a 1, b 0, b 1]
  simp only [ex_unif_pair]
  rw [← Law.ex_const_mul]
  exact Law.ex_mono _ fun c => Law.ex_le_const _ fun d => by
    linarith [(bounds (ν c) (ν d)).2, (bounds (ν c) (ν c)).1, nonneg (ν c) 0, nonneg (ν c) 1]

/-- The inequality for two variables φ and γ that are independent with probability 1/2. -/
theorem sq_mul_sq_le {Ω : Type} (μ : Law Ω) (φ γ : Ω → ℝ)
    (half : ∀ H : ℝ → ℝ → ℝ, (∀ x y, 0 ≤ H x y) → (μ.ex fun ω => μ.ex fun ω' => H (φ ω) (γ ω')) ≤ 2 * μ.ex fun ω => H (φ ω) (γ ω)) :
    μ.ex φ ^ 2 * μ.ex γ ^ 2 ≤ μ.ex fun ω => φ ω ^ 2 * γ ω ^ 2 := by
  have spread := mul_nonneg (sub_nonneg.2 (μ.ex_sq_le φ)) (sub_nonneg.2 (μ.ex_sq_le γ))
  obtain ⟨a, ha⟩ : ∃ a, (μ.ex fun ω => φ ω) = a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (μ.ex fun ω => γ ω) = c := ⟨_, rfl⟩
  have main := half (fun x y => x ^ 2 * y ^ 2 + (c ^ 2 * x ^ 2 - 4 * a * c ^ 2 * x) + (a ^ 2 * y ^ 2 - 4 * a ^ 2 * c * y) + 5 * a ^ 2 * c ^ 2)
    fun x y => by linarith [sq_nonneg (x * y - a * c), sq_nonneg (c * (x - a) + a * (y - c))]
  simp only [Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul] at main
  rw [ex_congr μ fun ω => mul_comm (φ ω ^ 2) (μ.ex fun ω => γ ω ^ 2), Law.ex_const_mul] at main
  rw [ha, hc] at main spread ⊢
  linarith

/-- **Reverse hypercontractivity,** for n bits ν i, which may have different biases. -/
theorem reverse_hypercontractivity (strong : |bias f| ≤ 1 / 4) {n : ℕ} (ν : Fin n → N → F2) (φ γ : (Fin n → F2) → ℝ) :
    ((unif (Fin n → N × N')).ex fun c => φ fun i => ν i (c i).1) ^ 2 *
        ((unif (Fin n → N × N')).ex fun c => γ fun i => ν i (c i).1 + f (c i).2) ^ 2 ≤
      (unif (Fin n → N × N')).ex fun c => (φ fun i => ν i (c i).1) ^ 2 * (γ fun i => ν i (c i).1 + f (c i).2) ^ 2 := by
  induction n with
  | zero =>
    rw [show φ = fun _ => φ 0 from funext fun _ => congrArg φ (funext fun i => i.elim0),
      show γ = fun _ => γ 0 from funext fun _ => congrArg γ (funext fun i => i.elim0)]
    simp only [Law.ex_const, le_refl]
  | succ n ih =>
    have cons (g : Fin (n + 1) → N × N' → F2) (d : N × N') (c : Fin n → N × N') :
        (fun i => g i ((Fin.cons d c : Fin (n + 1) → N × N') i)) = Fin.cons (g 0 d) fun i => g i.succ (c i) :=
      funext fun i => i.cases rfl fun _ => rfl
    have first (ψ : (Fin (n + 1) → N × N') → ℝ) :
        (unif _).ex ψ = (unif (N × N')).ex fun d => (unif (Fin n → N × N')).ex fun c => ψ (Fin.cons d c) :=
      congrArg (·.ex fun x => x) (law_finCons ψ)
    rw [first, first, first]
    simp only [cons fun i d => ν i d.1, cons fun i d => ν i d.1 + f d.2]
    let Φ (x : F2) : ℝ := (unif (Fin n → N × N')).ex fun c => φ (Fin.cons x fun i => ν i.succ (c i).1)
    let Γ (y : F2) : ℝ := (unif (Fin n → N × N')).ex fun c => γ (Fin.cons y fun i => ν i.succ (c i).1 + f (c i).2)
    refine (sq_mul_sq_le (unif (N × N')) (fun d => Φ (ν 0 d.1)) (fun d => Γ (ν 0 d.1 + f d.2)) fun H nonneg => ?_).trans
      (Law.ex_mono _ fun d => ih (fun i => ν i.succ) (fun x => φ (Fin.cons (ν 0 d.1) x)) fun y => γ (Fin.cons (ν 0 d.1 + f d.2) y))
    exact (ex_of_law (e := fun d : N × N' => d.1) (law_fst id) fun c =>
        (unif (N × N')).ex fun d => H (Φ (ν 0 c)) (Γ (ν 0 d.1 + f d.2))).trans_le
      (half_independent strong (H := fun x y => H (Φ x) (Γ y)) fun _ _ => nonneg _ _)

/-- **Lemma 7.2,** with ρ for the paper's θ. If the sum of the two noise strings is good with probability ρ, then for half
of the first strings it is still good with probability ρ²/2. The bits ν i of the first string may have different biases. -/
theorem most_noise_will_do {ν : I → N → F2} (strong : |bias f| ≤ 1 / 4) {good : (I → F2) → ℝ} (nonneg : ∀ n, 0 ≤ good n) (le : ∀ n, good n ≤ 1)
    {ρ : ℝ} (pos : 0 < ρ) (h : ρ ≤ (unif ((I → N) × (I → N'))).ex fun c => good fun i => ν i (c.1 i) + f (c.2 i)) :
    1 / 2 ≤ (unif (I → N)).pr fun c => ρ ^ 2 / 2 ≤ (unif (I → N')).ex fun c' => good fun i => ν i (c i) + f (c' i) := by
  classical
  let bad (n : I → F2) : ℝ := if ¬ρ ^ 2 / 2 ≤ (unif (I → N')).ex fun c' => good fun i => n i + f (c' i) then 1 else 0
  let e := Fintype.equivFin I
  let both : (Fin (Fintype.card I) → N × N') ≃ (I → N) × (I → N') :=
    ⟨fun c => (fun i => (c (e i)).1, fun i => (c (e i)).2), fun c j => (c.1 (e.symm j), c.2 (e.symm j)), fun c => by simp, fun c => by simp⟩
  have main : ((unif ((I → N) × (I → N'))).ex fun c => bad fun i => ν i (c.1 i)) ^ 2 *
      ((unif ((I → N) × (I → N'))).ex fun c => good fun i => ν i (c.1 i) + f (c.2 i)) ^ 2 ≤
      (unif ((I → N) × (I → N'))).ex fun c => (bad fun i => ν i (c.1 i)) ^ 2 * (good fun i => ν i (c.1 i) + f (c.2 i)) ^ 2 := by
    rw [← law_bijective both.bijective]
    have := reverse_hypercontractivity strong (fun j => ν (e.symm j)) (fun x => bad fun i => x (e i)) fun y => good fun i => y (e i)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  have upper : ((unif ((I → N) × (I → N'))).ex fun c => (bad fun i => ν i (c.1 i)) ^ 2 * (good fun i => ν i (c.1 i) + f (c.2 i)) ^ 2) ≤
      ρ ^ 2 / 2 * (unif (I → N)).ex fun c => bad fun i => ν i (c i) := by
    rw [ex_unif_pair, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun c => ?_
    have square := (unif (I → N')).ex_mono fun c' => (sq _).trans_le (mul_le_of_le_one_left (nonneg fun i => ν i (c i) + f (c' i)) (le _))
    simp only [Law.ex_const_mul, bad]
    split_ifs with small
    · norm_num
    · linarith [not_le.1 small]
  rw [ex_of_law (e := fun c : (I → N) × (I → N') => c.1) (law_fst id) fun c => bad fun i => ν i (c i)] at main
  replace main := ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le h 2) (sq_nonneg _)).trans main).trans upper
  simp only [bad] at main
  rw [← Law.pr_eq, Law.pr_not] at main
  generalize (unif (I → N)).pr _ = q at main ⊢
  by_contra few
  have := mul_pos (mul_pos (pow_pos pos 2) (show 0 < 1 - q by linarith [not_le.1 few])) (sub_pos.2 (not_le.1 few))
  linarith

end NearLinearGoldreich.Recovery
