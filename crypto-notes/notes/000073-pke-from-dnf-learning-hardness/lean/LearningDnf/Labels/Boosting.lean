import LearningDnf.Labels.OneRound

/-! # Boosting

The potential starts below H and is never negative, so the density is small in most rounds. The majority errs only on
examples that are always accepted. Hence the majority after a random number of rounds has a small error. -/

noncomputable section
namespace LearningDnf.Boosting
open Pke Finset Chance

variable {N s n t : ℕ} (W : Learner N (Fin s) s) (τ : Target N) (H : ℕ) [NeZero H]

/-- The margins after the rounds ρ, of which the newest comes first. -/
def marginAfter (ρ : Fin t → Round W τ H n) : Example N → ℤ :=
  margin W (fun i => ((ρ i).1, (ρ i).2.2))
    (voters W (fun i => ((ρ i).1, (ρ i).2.2)) (fun i r j => ((ρ i).2.1 r j).1) fun i r j => τ.sample ((ρ i).2.1 r j).2)

omit [NeZero H] in
theorem marginAfter_succ (ρ : Fin (t + 1) → Round W τ H n) : marginAfter W τ H ρ = fun e =>
    agreement (newVote W τ H (marginAfter W τ H (Fin.tail ρ)) (ρ 0) e.1) e.2 + marginAfter W τ H (Fin.tail ρ) e := by
  funext e
  rw [marginAfter, margin, Fin.sum_univ_succ]
  simp only [voters, Fin.cons_zero, Fin.cons_succ]
  rfl

theorem sum_density_le {k : ℕ} (n_pos : 0 < n) (s_pos : 0 < s) (two : 2 ≤ k) (log : 2 * s ≤ 2 ^ k)
    (weak : ∀ τ' : Target N, τ'.Reweights τ (2 * n) → 1 / s ≤ 1 - 2 * W.error τ') (R : ℕ) :
    (∑ t ∈ range R, (unif (Fin t → Round W τ H n)).ex fun ρ => density τ H (marginAfter W τ H ρ)) ≤
      2 * s * H + R * (k / n + 2 * s * (1 / H)) := by
  let Ψ t := (unif (Fin t → Round W τ H n)).ex fun ρ => potential τ H (marginAfter W τ H ρ)
  let d t := (unif (Fin t → Round W τ H n)).ex fun ρ => density τ H (marginAfter W τ H ρ)
  have pos : (0 : ℝ) < 2 * s := by positivity
  have start : Ψ 0 ≤ H := Law.ex_le_const _ fun ρ => Law.ex_le_const _ fun q => by
    have : marginAfter W τ H ρ (τ.sample q.2) = 0 := by simp [marginAfter, margin]
    have := q.1.2
    exact (Int.cast_le (n := H)).2 (by omega) |>.trans_eq (Int.cast_natCast H)
  have nonneg : 0 ≤ Ψ R := Law.const_le_ex _ fun _ => Law.const_le_ex _ fun _ =>
    Int.cast_zero.symm.trans_le (Int.cast_le.2 (le_max_left _ _))
  have falls t : d t + 2 * s * Ψ (t + 1) ≤ 2 * s * Ψ t + (k / n + 2 * s * (1 / H)) := by
    simp only [Ψ, d]
    rw [ex_cons, Law.ex_comm (unif (Round W τ H n))]
    simp only [marginAfter_succ, Fin.cons_zero, Fin.tail_cons]
    rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add, ← sub_le_iff_le_add', ← Law.ex_sub]
    refine Law.ex_le_const _ fun ρ => ?_
    have := mul_le_mul_of_nonneg_left (potential_falls W τ H (marginAfter W τ H ρ) n_pos s_pos two log weak) pos.le
    rw [mul_add, mul_sub, mul_div_cancel₀ _ pos.ne'] at this
    linarith
  have total : ∑ t ∈ range R, d t + 2 * s * Ψ R ≤ 2 * s * Ψ 0 + R * (k / n + 2 * s * (1 / H)) := by
    clear nonneg
    induction R with
    | zero => simp
    | succ R ih => rw [sum_range_succ]; push_cast; linarith [falls R]
  linarith [mul_nonneg pos.le nonneg, mul_le_mul_of_nonneg_left start pos.le]

/-- The majority says 1 if the label 0 has no positive margin. It errs at most as often as a trial is accepted. -/
theorem majority_errs_le (ρ : Fin t → Round W τ H n) :
    ((unif τ.Ξ).pr fun ξ => (trial (marginAfter W τ H ρ) 0 (τ.point ξ, 0)).1 ≠ τ.f (τ.point ξ)) ≤
      density τ H (marginAfter W τ H ρ) := by
  rw [← pr_unif_snd (Ξ := Fin H)]
  refine Law.pr_mono _ fun q wrong => accepted_iff.2 ?_
  have flip : ∀ a : F2, agreement a 1 = -agreement a 0 := by decide
  have opposite : marginAfter W τ H ρ (τ.point q.2, 1) = -marginAfter W τ H ρ (τ.point q.2, 0) := by
    simp only [marginAfter, margin, flip, sum_neg_distrib]
  unfold Target.sample
  rcases F2.eq_zero_or_one (τ.f (τ.point q.2)) with label | label <;> rw [label] at wrong ⊢
  · have := accepted_iff.1 (F2.eq_one_of_ne_zero wrong); omega
  · have := mt accepted_iff.2 wrong; omega

/-- The learner that stops after a random number of rounds below R. -/
theorem exists_boosted {R M : ℕ} [NeZero R] (two : 2 ≤ M) (hs : s ≤ M) (hn : n ≤ M) (hN : N + 2 ≤ M) (hR : R ≤ M) :
    ∃ A : Learner N (Fin R × Fin s × Fin n) (M ^ 15), ∀ τ, A.error τ ≤
      (∑ t ∈ range R, (unif (Fin t → Round W τ H n)).ex fun ρ => density τ H (marginAfter W τ H ρ)) / R := by
  let C := Fin R → (W.Ω × F2) × (Fin s → Fin n → Fin H)
  let early (t : Fin R) : Fin t → Fin R := Fin.castLE t.2.le
  let predict (c : Fin R × C) : Predictor N (Fin R × Fin s × Fin n) := fun p =>
    (trial (margin W (fun i => (c.2 (early c.1 i)).1) (voters W (fun i => (c.2 (early c.1 i)).1)
      (fun i => (c.2 (early c.1 i)).2) fun i r j => p.1 (early c.1 i, r, j))) 0 (p.2, 0)).1
  have circuit (c : Fin R × C) : HasCirc (predict c) (M ^ 15) := by
    have ht : (c.1 : ℕ) ≤ M := c.1.2.le.trans hR
    have trained := (hasCirc_voters W two hs hn hN ht (fun i => (c.2 (early c.1 i)).1)
      fun i => (c.2 (early c.1 i)).2).comp_proj
      (f := fun (p : (Fin R × Fin s × Fin n → Example N) × V N) i r j => p.1 (early c.1 i, r, j)) (by fun_prop)
    have := IsProj.id.fst.comp_circ ((hasCirc_trial W two hs ht (fun i => (c.2 (early c.1 i)).1) 0).comp
      (trained.prodMk ((IsProj.id.snd.prodMk (.const (0 : F2))).hasCirc (s := 0))))
    exact this.mono (by monomial_bound two)
  refine ⟨⟨.of (Fin R × C), predict, circuit⟩, fun τ => (ex_unif_pair fun c => τ.error (predict c)).trans_le ?_⟩
  let zip : C × (Fin R × Fin s × Fin n → τ.Ξ) ≃ (Fin R → Round W τ H n) :=
    ⟨fun p i => ((p.1 i).1.1, fun r j => ((p.1 i).2 r j, p.2 (i, r, j)), (p.1 i).1.2),
      fun ρ => (fun i => (((ρ i).1, (ρ i).2.2), fun r j => ((ρ i).2.1 r j).1), fun q => ((ρ q.1).2.1 q.2.1 q.2.2).2),
      fun _ => rfl, fun _ => rfl⟩
  have stop (t : Fin R) : ((unif C).ex fun c => τ.error (predict (t, c))) ≤
      (unif (Fin t → Round W τ H n)).ex fun ρ => density τ H (marginAfter W τ H ρ) := by
    rw [← ex_restrict (e := early t) (Fin.castLE_injective _), ← law_bijective zip.bijective]
    refine le_trans ?_ (ex_unif_pair fun p => density τ H (marginAfter W τ H fun i => zip p (early t i))).ge
    refine Law.ex_mono _ fun c => Law.ex_mono _ fun X => ?_
    have same (x : V N) : predict (t, c) (fun i => τ.sample (X i), x) =
        (trial (marginAfter W τ H fun i => zip (c, X) (early t i)) 0 (x, 0)).1 := rfl
    simp only [same]
    exact majority_errs_le W τ H _
  refine (Law.ex_mono _ stop).trans_eq ?_
  rw [ex_unif, Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_range]

/-- **Boosting.** A learner with an edge of 1/s under all smooth reweightings gives a learner with error 1/N. -/
theorem boost {k : ℕ} (N_pos : 0 < N) (N_le : N ≤ s) (two_le : 2 ≤ k) (k_le : k ≤ s) (log : 2 * s ≤ 2 ^ k) :
    ∃ A : Learner N (Fin (s ^ 150)) (s ^ 150), ∀ τ : Target N,
      (∀ τ' : Target N, τ'.Reweights τ (4 * N * k) → 1 / s ≤ 1 - 2 * W.error τ') → A.error τ ≤ 1 / N := by
  have two : 2 ≤ s := two_le.trans k_le
  have s_pos : 0 < s := by omega
  have k_pos : 0 < k := by omega
  have : NeZero (8 * s * N) := ⟨Nat.pos_iff_ne_zero.1 (by positivity)⟩
  have : NeZero ((8 * s * N) ^ 2) := ⟨Nat.pos_iff_ne_zero.1 (by positivity)⟩
  obtain ⟨A, errs⟩ := exists_boosted (n := 2 * N * k) (R := (8 * s * N) ^ 2) (M := s ^ 10) W (8 * s * N)
    (by monomial_bound two) (by monomial_bound two) (by monomial_bound two) (by monomial_bound two) (by monomial_bound two)
  obtain ⟨A', same⟩ := A.enlarge (s' := s ^ 150) (by simp only [Fintype.card_prod, Fintype.card_fin]; monomial_bound two)
    (pow_mul s 10 15).ge
  refine ⟨A', fun τ weak => (same τ).trans_le ((errs τ).trans ?_)⟩
  rw [show 4 * N * k = 2 * (2 * N * k) by ring] at weak
  refine (div_le_div_of_nonneg_right (sum_density_le W τ _ (by positivity) s_pos two_le log weak _)
    (Nat.cast_nonneg _)).trans_eq ?_
  have : (0 : ℝ) < s := Nat.cast_pos.2 s_pos
  have : (0 : ℝ) < k := Nat.cast_pos.2 k_pos
  have : (0 : ℝ) < N := Nat.cast_pos.2 N_pos
  push_cast
  field_simp
  ring

end LearningDnf.Boosting
