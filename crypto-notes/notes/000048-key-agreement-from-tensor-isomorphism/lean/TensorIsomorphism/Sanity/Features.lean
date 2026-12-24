import Shared.Probability.Part
import TensorIsomorphism.Forms.Feasible
import TensorIsomorphism.Sanity.Forms
import TensorIsomorphism.Time.Cubic

/-!
# What the definitions reject

Masks do not hide if they preserve a feature that a small circuit detects, moves without a choice make no ladder, and a
key is not secure if a small circuit reads it from the messages.
-/

noncomputable section
namespace TensorIsomorphism.Sanity
open Complexity Cryptography Matrix

variable {𝒜 : Adversaries} {t : ℕ} {ε : ℝ}

/-- A feature that masks preserve, and that occurs with probability `p`, gives the advantage `p (1 - p)`: two objects
are unrelated if only the first has it. -/
theorem feature_refutes {X G : Type} [Bits X] [Finite G] [Nonempty G] {μ : Law X} {mask : G → X → X} {feature : X → F2}
    (test : HasCirc feature t) (preserved : ∀ g x, feature (mask g x) = feature x)
    (hide : MasksHide 𝒜 μ mask (9 * (2 * t + 1) + 2) ε) : μ.pr (feature · = 1) * (1 - μ.pr (feature · = 1)) ≤ ε := by
  have circuit : HasCirc (fun p : X × X => feature p.1 * (feature p.2 + 1)) (2 * t + 1) :=
    (HasCirc.op (fun a b => a * (b + 1)) (test.comp_proj IsProj.id.fst) (test.comp_proj IsProj.id.snd)).mono (by omega)
  have onlyFirst : ∀ a b : F2, a * (b + 1) = 1 ↔ a = 1 ∧ ¬b = 1 := by decide
  have masked : (maskedPair μ mask).pr (fun p => feature p.1 * (feature p.2 + 1) = 1) = 0 :=
    (μ.ex_congr fun x => (unif G).pr_eq_zero fun g => by simp [onlyFirst, preserved]).trans (μ.ex_const 0)
  have bound := Adversaries.CannotTell.indist hide le_rfl _ circuit
  rw [masked, zero_sub, abs_neg, Law.pr_congr _ fun p => onlyFirst _ _,
    Law.pr_prod_and μ μ (feature · = 1) (¬feature · = 1), Law.pr_not] at bound
  exact (le_abs_self _).trans bound

open Classical in
/-- One such feature is the invertibility of a square matrix `d x` that is uniform if `x` is. -/
theorem invertibility_refutes {X G : Type} [Bits X] [Finite X] [Nonempty X] [Finite G] [Nonempty G] {mask : G → X → X}
    {F : GF} {n : ℕ} {d : X → Mat F n n} (pos : 1 ≤ n) (uniform : law d = unif _)
    (test : HasCirc (fun x => if IsUnit (d x) then (1 : F2) else 0) t)
    (preserved : ∀ g x, IsUnit (d (mask g x)) ↔ IsUnit (d x))
    (hide : MasksHide 𝒜 (unif X) mask (9 * (2 * t + 1) + 2) ε) : 1 / (16 * F.q) ≤ ε := by
  refine le_trans ?_ (feature_refutes test (fun g x => if_congr (preserved g x) rfl rfl) hide)
  have sometimes : 1 / 4 / (F.q : ℝ) ≤ 1 - (unif (Mat F n n)).pr IsUnit := by
    have rank := le_pr_rank_eq (m := Fin n) (n := Fin n) (K := F) (r := n - 1) (by simp) (by simp)
    rw [Fintype.card_fin, show n - (n - 1) = 1 by omega, pow_one, GF.card] at rank
    rw [← Law.pr_not]
    refine rank.trans (Law.pr_mono _ fun A low unit => ?_)
    have := rank_of_isUnit A unit
    rw [Fintype.card_fin] at this
    omega
  rw [Law.pr_congr _ fun _ => Ne.ite_eq_left_iff one_ne_zero, pr_unif_comp uniform]
  calc 1 / (16 * F.q : ℝ) = 1 / 4 * (1 / 4 / F.q) := by ring
    _ ≤ _ := mul_le_mul quarter_lt_pr_isUnit.le sometimes (by positivity) (Law.pr_nonneg ..)

private theorem ptime_F : PTime enc fun p : GF × ℕ => p.1 := PTime.self.fst
private theorem ptime_n : PTime enc fun p : GF × ℕ => p.2 := PTime.self.snd

/-- With one slice a tensor is a matrix, masks preserve its rank, and decisional tensor isomorphism fails against
polynomial size. -/
theorem one_slice_fails : ∃ c : ℕ, ∀ (𝒜 : Adversaries) (F : GF) (n : ℕ) (ε : ℝ), 1 ≤ n →
    DTI 𝒜 F ⟨1, n, n⟩ ((n + F.q) ^ c) ε → 1 / (16 * F.q) ≤ ε := by
  classical
  have hF := ptime_F
  have hn := ptime_n
  obtain ⟨s, small, circuit⟩ := PTime.hasCirc (e := enc)
    (f := fun (p : GF × ℕ) (T : Tensor p.1 ⟨1, p.2, p.2⟩) => if IsUnit (T 0) then (1 : F2) else 0)
    (by polytime) (by polytime) (.const F2)
  obtain ⟨c, le⟩ := exists_le_pow (w := fun p => 9 * (2 * s p + 1) + 2) (by polytime)
  refine ⟨c, fun 𝒜 F n ε pos hide => invertibility_refutes pos (law_apply (K := fun _ : Fin 1 => Mat F n n) 0)
    (circuit (F, n)) (fun (R, P, Q) T => ?_) (Adversaries.CannotTell.mono hide (le F n) le_rfl)⟩
  have scalar : R.val 0 0 ≠ 0 := by simpa [det_unique] using (isUnits_det_units R).ne_zero
  simp [maskTensor, isUnit_iff_isUnit_det, scalar, (isUnits_det_units P).ne_zero, (isUnits_det_units Q).ne_zero]

/-- The diagonals of a list of forms. -/
def diagonals {F : GF} {τ : FormType} {k v : ℕ} (f : Fin k → Form F τ v) : Mat F k v := of fun i j => (f i).matrix j j

/-- If `q` is even, a change of variables acts on the diagonal of a symmetric matrix through the squares of its
entries. -/
theorem diagonals_mask {F : GF} [CharP F 2] {k v : ℕ} (R : GLn F k) (Q : GLn F v) (f : Fin k → Form F .symmetric v) :
    diagonals (maskForms (R, Q) f) = R.val * (diagonals f * (Q.val.map (frobenius F 2))ᵀ) := by
  ext i r
  have each (g : Form F .symmetric v) : (g.subst Q.val).matrix r r = ∑ s, g.matrix s s * Q.val r s ^ 2 := by
    have rest : (g.matrix - diagonal g.matrix.diag).IsAlt := by
      refine ⟨fun a b => ?_, fun a => by simp⟩
      rw [CharTwo.neg_eq]
      exact (((show g.matrix.IsSymm from g.fits_matrix).sub (isSymm_diagonal _)).apply ..)
    have zero := (Form.isAlt_sandwich rest Q.val).diag r
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero] at zero
    rw [matrix_subst (by decide) Q.val g, zero, mul_apply]
    exact Finset.sum_congr rfl fun s _ => by simp [mul_diagonal]; ring
  refine (congrFun (congrFun (map_sum Form.matrixₗ (fun j => R.val i j • (f j).subst Q.val) _) r) r).trans ?_
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (each (f j))

/-- So the assumption on symmetric matrices fails at the format `(n, n)` if `q` is even (Section 8.3). -/
theorem symmetric_even_fails : ∃ c : ℕ, ∀ (𝒜 : Adversaries) (F : GF) [CharP F 2] (n : ℕ) (ε : ℝ), 1 ≤ n →
    DFI 𝒜 F .symmetric n n ((n + F.q) ^ c) ε → 1 / (16 * F.q) ≤ ε := by
  classical
  have hF := ptime_F
  have hn := ptime_n
  obtain ⟨s, small, circuit⟩ := PTime.hasCirc (e := enc)
    (f := fun (p : GF × ℕ) (f : Fin p.2 → Form p.1 .symmetric p.2) => if IsUnit (diagonals f) then (1 : F2) else 0)
    (by simp only [diagonals, Form.matrix, of_apply, le_refl, ite_true]; polytime) (by polytime) (.const F2)
  obtain ⟨c, le⟩ := exists_le_pow (w := fun p => 9 * (2 * s p + 1) + 2) (by polytime)
  refine ⟨c, fun 𝒜 F _ n ε pos hide => invertibility_refutes pos ?_ (circuit (F, n)) (fun (R, Q) f => ?_)
    (Adversaries.CannotTell.mono hide (le F n) le_rfl)⟩
  · refine law_of_surjective (.mk' diagonals fun f g => Matrix.ext fun i j => ?_) fun D => ?_
    · exact congrFun (congrFun (map_add Form.matrixₗ (f i) (g i)) j) j
    · refine ⟨fun i => .ofMatrix _ (diagonal (D i)), Matrix.ext fun i j => ?_⟩
      simp [diagonals, Form.matrix, Form.orZero_ofMatrix, FormType.lt_gain]
  · have squares : (Q.val.map (frobenius F 2)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero _).2 (isUnits_det_units Q).ne_zero
    simp [diagonals_mask, isUnit_iff_isUnit_det, squares, (isUnits_det_units R).ne_zero]

/-- Bob's choice is the only source of bias: if no move offers one, then `ζ` and `δ` cannot both be small. -/
theorem choice_is_needed {𝓛 : Ladder} {ζ δ : ℝ} (valid : 𝓛.Valid ζ δ t) (single : ∀ j, Subsingleton (𝓛.move j).Child) :
    1 ≤ 𝓛.L * ζ + δ := by
  have live (j : ℕ) (le : j ≤ 𝓛.L) : 1 - j * ζ ≤ (𝓛.μ j).pr fun x => ∃ w, 𝓛.Live j x w := by
    induction j with
    | zero =>
      rw [← valid.top.1, Law.pr_map, Law.pr_eq_one_iff.2 fun p mem => ⟨p.2, valid.top.2 p mem⟩]
      simp
    | succ j ih =>
      obtain ⟨u⟩ := Ladder.nonempty_child (𝓛 := 𝓛) ⟨j, le⟩
      obtain ⟨sampler, -, close⟩ := valid.preimage_sampling j le u
      have near := (abs_le.1 (close fun p => ∃ w, 𝓛.Live (j + 1) p.2 w)).1
      have kept : ((𝓛.μ j).pr fun y => ∃ w, 𝓛.Live j y w) ≤ (𝓛.μ j).ex fun y =>
          (𝓛.move j).coins.pr fun ρ => ∃ w, 𝓛.Live (j + 1) ((𝓛.move j).child u y ρ) w :=
        Law.pr_le_ex _ (fun _ => Law.pr_nonneg ..) fun y ⟨w, h⟩ => (Law.pr_eq_one _ fun ρ => by
          rw [(single j).elim u ((𝓛.move j).correct y w ρ).1]
          exact ⟨_, valid.correct_child j le y w ρ h⟩).ge
      have same : ((𝓛.μ (j + 1)).ex fun x => sampler.pr fun _ => ∃ w, 𝓛.Live (j + 1) x w) =
          (𝓛.μ (j + 1)).pr fun x => ∃ w, 𝓛.Live (j + 1) x w := Law.ex_congr _ fun _ => Law.ex_const ..
      simp only [Law.pr_bind, Law.pr_map, same] at near
      push_cast
      linarith [ih (by omega)]
  have last := (live _ le_rfl).trans (Law.pr_mono _ fun x ⟨w, h⟩ => valid.read.1 x w h)
  linarith [valid.read.2.1]

/-- A protocol that shows its key is not secure. -/
theorem shown_key_insecure {A B M : Type} [Bits M] {P : Protocol A B M F2} {read : (Fin P.messages → M) → F2}
    (small : HasCirc read t) (reads : ∀ a b, read (P.view a b) = P.keyA a (P.transcript a b))
    (secure : Secure 𝒜 P (9 * (t + 1) + 2) ε) : 1 / 2 ≤ ε := by
  have circuit : HasCirc (fun p : (Fin P.messages → M) × F2 => read p.1 + p.2) (t + 1) :=
    HasCirc.op (t := 0) (· + ·) (small.comp_proj IsProj.id.fst) IsProj.id.snd.hasCirc
  have twice : ∀ κ : F2, ¬κ + κ = 1 := by decide
  have real : P.session.pr (fun p => read p.1 + p.2 = 1) = 0 :=
    (P.secretA.ex_congr fun a => P.secretB.pr_eq_zero fun b => by simp [reads, twice]).trans (Law.ex_const ..)
  have half (κ : F2) : (unif F2).pr (κ + · = 1) = 1 / 2 := by
    rw [Law.pr_congr _ fun _ => eq_sub_iff_add_eq'.symm, pr_unif_eq, ZMod.card, Nat.cast_ofNat]
  have bound := Adversaries.CannotTell.indist secure le_rfl _ circuit
  rw [real, Law.pr_prod] at bound
  simp only [half, Law.ex_const, zero_sub, abs_neg] at bound
  exact (le_abs_self _).trans bound

end TensorIsomorphism.Sanity
