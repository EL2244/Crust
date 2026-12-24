import Toolkit.ModelTests
import Toolkit.Statements.CompressionLimits
import Toolkit.Statements.ErrorDistributions
import Toolkit.Statements.HiddenStructure
import Toolkit.Statements.HintsAndSecrets
import Toolkit.Statements.VisibleStructure
/-!
# Checks on the definitions

A distribution that is conditioned on an impossible event is left as it was, which could make a target equal to its source.
This file checks that the conditioned distributions of the statements are not of that kind. For the Gaussians, see
`mass_gaussian` and `mass_wholeGaussian`. It also checks that LWE and binary LPN are those of the shared library, that
instances are stored entry by entry, and that broken objects fail the definitions.
-/
namespace Toolkit.Sanity
open Classical Law Matrix

/-! ## The conditioned distributions are what their names say -/

/-- `μ` gives the same probability to all the points of `E`, and none to the others. -/
def UniformOn {α : Type} (μ : Law α) (E : α → Prop) : Prop := ∃ p, ∀ x, μ.mass x = if E x then p else 0

theorem uniformOn_cond {α : Type} [Finite α] [Nonempty α] {E : α → Prop} (x : α) (h : E x) :
    UniformOn ((unif α).cond E) E :=
  ⟨1 / Nat.card α / (unif α).pr E, fun y => by rw [mass_cond (pr_unif_pos ⟨x, h⟩), mass_unif']⟩

variable {R : Type} [CommRing R] [Finite R] {q n t : ℕ}

omit [Finite R] in
theorem exists_weight [Nontrivial R] [DecidableEq R] (h : t ≤ n) :
    ∃ x : Fin n → R, (∀ j, x j = 0 ∨ x j = 1) ∧ hammingNorm x = t := by
  obtain ⟨S, -, size⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := t) (by simpa)
  refine ⟨fun j => if j ∈ S then 1 else 0, fun j => by by_cases h : j ∈ S <;> simp [h], size ▸ congrArg Finset.card ?_⟩
  ext j; simp

theorem exact_weight [Nontrivial R] (h : t ≤ n) : UniformOn (exactWeight R (Fin n) t) (hammingNorm · = t) :=
  let ⟨x, _, weight⟩ := exists_weight (R := R) h
  uniformOn_cond x weight

theorem ternary_vectors [NeZero q] [Fact (1 < q)] (h : t ≤ n) :
    UniformOn (ternary q n t) fun x => (∀ j, x j = 0 ∨ x j = 1 ∨ x j = -1) ∧ hammingNorm x = t :=
  let ⟨x, bits, weight⟩ := exists_weight (R := ZMod q) h
  uniformOn_cond x ⟨fun j => (bits j).imp_right .inl, weight⟩

theorem signed_shuffle [NeZero q] [NeZero n] :
    UniformOn (signedShuffle q n) fun x => Function.Bijective x.1 ∧ ∀ i, x.2 i = 1 ∨ x.2 i = -1 :=
  uniformOn_cond (id, 1) ⟨Function.bijective_id, fun _ => .inl rfl⟩

theorem sparse_list [Nontrivial R] [NeZero n] (h : t ≤ n) :
    UniformOn (sparseList R n t) fun l => Function.Injective (fun a => (l a).1) ∧ ∀ a, (l a).2 ≠ 0 :=
  uniformOn_cond (fun a => (a.castLE h, 1)) ⟨Fin.castLE_injective h, fun _ => one_ne_zero⟩

theorem invertible_matrices : UniformOn (uniformGL R (Fin n)) fun M => IsUnit M.det := uniformOn_cond 1 (by simp)

theorem symmetric_matrices : UniformOn (symmetricBlocks R n t) fun A =>
    (A.submatrix (fun i : Fin n => ⟨i, by omega⟩) id).IsSymm ∧
      (A.submatrix (fun i : Fin n => ⟨n + i, by omega⟩) id).IsSymm :=
  uniformOn_cond 0 ⟨rfl, rfl⟩

/-- An LPN error is nonzero with probability `τ`. -/
theorem error_rate [Nontrivial R] {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : (lpnError R τ).pr (· ≠ 0) = τ := by
  have nonzero : ((unif R).cond (· ≠ 0)).pr (· ≠ 0) = 1 := pr_cond_self (pr_unif_pos ⟨1, one_ne_zero⟩)
  rw [lpnError, pr_bind', ex_coin h0 h1, ite_eq_left rfl, nonzero]
  simp

/-- A binomial error has mean `0` and variance `η / 2`. -/
theorem binomial_moments (η : ℕ) : ((Bin η).ex fun x => x) = 0 ∧ ((Bin η).ex fun x => (x : ℝ) ^ 2) = η / 2 := by
  induction η with
  | zero => simp [ex_Bin_zero]
  | succ η ih =>
    rw [ex_Bin_succ, ex_Bin_succ]
    refine ⟨(ex_congr _ fun x => by push_cast; ring).trans ih.1, ?_⟩
    refine (ex_congr (ψ := fun x : ℤ => (x : ℝ) ^ 2 + 1 / 2) _ fun x => by push_cast; ring).trans ?_
    rw [ex_add, ex_const, ih.2]
    push_cast; ring

/-! ## LWE and binary LPN are those of the shared library -/

theorem lwe_eq [NeZero q] (m : ℕ) (ψ : Law ℤ) : LWE n m q ψ = Cryptography.lwe q n m (ψ.map Int.cast) := rfl

theorem lpn_eq (m : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : LPN (ZMod 2) n m τ = Cryptography.lpn n m τ := by
  have rate : (lpnError (ZMod 2) τ).pr (· = 1) = τ := (pr_congr _ (by decide)).trans (error_rate (R := ZMod 2) h0 h1)
  have bit : lpnError (ZMod 2) τ = bernoulliBit τ := ((lpnError _ τ).map_eq_bernoulliBit fun x => x).trans (congrArg _ rate)
  rw [LPN, bit]; rfl

/-! ## Instances are stored entry by entry -/

theorem samples_cells (m : ℕ) : cells (Samples (ZMod q) (Fin m) (Fin n)) = m * n + m := by simp

theorem samples_written (m : ℕ) : ∃ words, Written q (Samples (ZMod q) (Fin m) (Fin n)) words :=
  ⟨_, .pair (.array m (.array n .residue)) (.array m .residue)⟩

/-- So are the inputs of the key holder's programs in Section 7, and the test on the word RAM applies to them. -/
theorem triangular_written (r k : ℕ) :
    ∃ words, Written q (Matrix (Fin r) (Fin r × Fin k) (ZMod q) × (Fin r → ZMod q)) words :=
  ⟨_, .pair (.array r (.blocks r k .residue)) (.array r .residue)⟩

theorem key_written (p t : ℕ → ℕ) (L : ℕ) (small : ∀ i < L, p i + n ≤ q ^ 2) :
    ∃ words, Written q (FastProduct.Key (ZMod q) n p t L) words := by
  induction L with
  | zero => exact ⟨_, .array _ (.array n .residue)⟩
  | succ L ih =>
    obtain ⟨_, earlier⟩ := ih fun i h => small i (by omega)
    exact ⟨_, .pair earlier (.array _ (.array _ (.pair (.position (small L (by omega))) .residue)))⟩

/-! ## Broken objects fail -/

variable (B : Operations)

/-- Uniform errors leave nothing to distinguish. -/
theorem uniform_errors (m : ℕ) (D) : (Plain R n m (unif _)).adv D = 0 :=
  (decision_adv _ _ _ _).trans (by rw [sub_self, abs_zero])

/-- Without unknowns or errors the label is zero. -/
theorem zero_label : (Plain (ZMod 2) 0 1 (pure 0)).adv (fun x => pure (decide (x.2 = 0))) = 1 / 2 := by
  have accepts : accAt (unif (Matrix (Fin 1) (Fin 0) (ZMod 2))) (unif _) (fun x => pure (decide (x.2 = 0)))
      = fun e => if e = 0 then 1 else 0 := funext fun e => by
    simp [accAt, acc, show ∀ (A : Matrix (Fin 1) (Fin 0) (ZMod 2)) s, A *ᵥ s = 0 from fun _ _ => rfl]
  refine (decision_adv _ _ _ _).trans ?_
  rw [accepts, ex_unif]
  norm_num

/-- So the first problem does not reduce to the second, whatever the operations and the number of steps. -/
theorem no_reduction (N k c : ℕ) :
    ¬ Reduces B (Plain (ZMod 2) 0 1 (unif _)).adv (Plain (ZMod 2) 0 1 (pure 0)).adv N k c fun ε => ε := by
  rintro ⟨W, -, bound⟩
  have impossible := zero_label.symm.trans_le (bound _ 0 fun i => (uniform_errors _ _).le)
  norm_num at impossible

/-- The first problem is hard, and a program of eight steps breaks the second. -/
theorem hard_or_not [Arith B (ZMod 2)] (T : ℕ) :
    Hard B (Plain (ZMod 2) 0 1 (unif _)).adv T 0 ∧ ¬ Hard B (Plain (ZMod 2) 0 1 (pure 0)).adv 8 (1 / 4) := by
  refine ⟨fun D _ => (uniform_errors _ D).le, fun hard => ?_⟩
  have impossible := zero_label.symm.trans_le
    (hard _ ((Computes.eqVec Computes.id.snd (Computes.const (y := 0))).le (by simp)))
  norm_num at impossible

/-- The same holds on the word RAM. -/
theorem hard_for_ram_or_not {input} (written : Written 2 (Samples (ZMod 2) (Fin 1) (Fin 0)) input) (w time : ℕ) :
    HardForRAM (Plain (ZMod 2) 0 1 (unif _)).decision input w time 0 ∧
    ¬ HardForRAM (Plain (ZMod 2) 0 1 (pure 0)).decision input 8 150 (1 / 4) := by
  have := (prices_are_met 2).1
  refine ⟨fun machine advice _ => ?_, fun hard => (hard_or_not (ordinary 2) 0).2
    (hard_of_ram _ written (by simp) (by norm_num) hard)⟩
  have same := uniform_errors (R := ZMod 2) (n := 0) 1
    fun x => advice.map fun stream => decide (machine.Outputs w (input x) stream [1] time)
  simpa [Decision.adv, pr_bind'] using same.le

/-- A hint is about the error in the labels: revealing all of it breaks the first problem. -/
theorem hint_matters :
    ((Plain (ZMod 2) 0 1 (unif _)).withHint fun _ e => e).adv (fun x => pure (decide (x.1.2 = x.2))) = 1 / 2 := by
  have guess (b : Fin 1 → ZMod 2) : ((unif (Fin 1 → ZMod 2)).ex fun e => if b = e then (1 : ℝ) else 0) = 1 / 2 := by
    rw [ex_unif]; simp
  simp [Decision.adv_eq, Cryptography.NoisyEquations.withHint, acc, guess,
    show ∀ (A : Matrix (Fin 1) (Fin 0) (ZMod 2)) s, A *ᵥ s = 0 from fun _ _ => rfl]
  norm_num

/-- A key with the trapdoor zero shows its gadget. -/
theorem zero_trapdoor {r m ℓ : ℕ} (G : Matrix (Fin r) (Fin ℓ) R) :
    (vsUniform (trapdoorKey (m := Fin m) (pure 0) G)).adv (fun key => pure (decide (key.2 = G)))
      = 1 - 1 / Nat.card (Matrix (Fin r) (Fin ℓ) R) := by
  have zero : columns (Fin ℓ) (pure 0 : Law (Fin m → R)) = pure 0 := by
    simp only [columns, iid, pure_eq, pi_pure]; rfl
  have random : (unif (Matrix (Fin r) (Fin m) R × Matrix (Fin r) (Fin ℓ) R)).ex
      (acc fun key => pure (decide (key.2 = G))) = 1 / Nat.card (Matrix (Fin r) (Fin ℓ) R) := by
    rw [← mass_unif' G, mass_def, ← pr_unif_snd (Ξ := Matrix (Fin r) (Fin m) R), pr_eq]
    exact ex_congr _ fun key => by simp [acc]
  have real : (trapdoorKey (m := Fin m) (pure 0) G).ex (acc fun key => pure (decide (key.2 = G))) = 1 := by
    rw [trapdoorKey, zero]
    simp [acc]
  rw [Decision.adv_eq, vsUniform, real, random, abs_of_nonneg]
  rw [← mass_unif' G]
  exact sub_nonneg.2 (mass_le_one _ _)

/-- With too few digits, no program finds preimages: one bit does not reach `2` modulo `3`. -/
theorem too_few_digits (c : ℕ) : ¬ FindsPreimages B 3 1 1 2 0 c := by
  rintro ⟨solve, -, solves⟩
  obtain ⟨equation, digit⟩ := solves 0 0 0 fun _ => 2
  have entry := congrFun equation 0
  simp [upperFrom, gadget, mulVec, dotProduct, Fintype.sum_prod_type] at entry digit
  rw [entry] at digit
  exact absurd digit (by decide)

omit [Finite R] in
/-- The zero code embeds in every code, by the identity, and the whole space embeds in no proper code. -/
theorem embeds_or_not [Nontrivial R] {m m' r w : ℕ} (H : Matrix (Fin (r + 1)) (Fin m') R) (T : Matrix (Fin m') (Fin m) R) :
    SparseEmbeds 1 (0 : Matrix (Fin m) (Fin n) R) (1 : Matrix (Fin m) (Fin m) R) 1 ∧ ¬ SparseEmbeds w (1 : Matrix (Fin m) (Fin m) R) H T := by
  refine ⟨⟨fun i => ?_, by simp, fun y => ⟨y, by simp⟩⟩, fun ⟨_, vanishes, onto⟩ => ?_⟩
  · exact Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_apply, ne_eq, ite_eq_right_iff, not_forall] at ha hb
      exact ha.1.symm.trans hb.1
  · obtain ⟨x, one⟩ := onto 1
    rw [Matrix.mul_one] at vanishes
    simpa [vanishes] using congrFun one 0

end Toolkit.Sanity
