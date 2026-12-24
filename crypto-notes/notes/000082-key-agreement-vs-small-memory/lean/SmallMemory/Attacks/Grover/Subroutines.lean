import SmallMemory.Attacks.Grover.Runs
import Shared.Probability.Divergence.ChangeOfMeasure

/-!
# Subroutines that may err

The lookups of Section 5.2 are only close to exact, and their errors add up. We allow an error of `δ`, in norm, for each query, so
that counting the queries also counts the errors.

A subroutine that is called in superposition must measure nothing and leave nothing behind. So it computes, uses the result and
runs backwards (`Samples.uncompute`). That gives both the sign flips of Grover's algorithm and a clean lookup from a
randomized one.
-/

noncomputable section
namespace SmallMemory.Attacks.Grover
open Matrix Finset Shared.Quantum
variable {W X Y α β γ α' β' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype α] [Fintype β] [Fintype γ] {H : W → X → Y} {δ : NNReal} {m m' q q' a : ℕ}

/-! ## Operators -/

/-- With `q` queries and `m` qubits of workspace, Eve applies `V w` up to an error of `q δ`. -/
structure Applies (H : W → X → Y) (δ : NNReal) (m q : ℕ) (V : W → Matrix β α ℂ) : Prop where
  opNorm_le : ∀ w, (V w).opNorm ≤ 1
  close : ∃ U, Runs H m q U ∧ ∀ w, (U w - V w).opNorm ≤ q * (δ : ℝ)

namespace Applies
variable {V V' : W → Matrix β α ℂ}

theorem congr (h : Applies H δ m q V) (eq : ∀ w, V' w = V w) : Applies H δ m q V' := funext eq ▸ h

theorem of_runs (h : Runs H m q V) : Applies H δ m q V :=
  ⟨h.opNorm_le, V, h, fun w => by simpa using mul_nonneg q.cast_nonneg δ.coe_nonneg⟩

theorem const {K : Matrix β α ℂ} (h : K.opNorm ≤ 1) : Applies H δ m 0 fun _ => K := of_runs (.const h)

theorem andThen {V' : W → Matrix γ β ℂ} (h : Applies H δ m q V) (h' : Applies H δ m q' V') :
    Applies H δ m (q + q') fun w => V' w * V w := by
  obtain ⟨small, U, runs, close⟩ := h
  obtain ⟨small', U', runs', close'⟩ := h'
  refine ⟨fun w => opNorm_mul_le_one (small' w) (small w), _, runs.andThen runs', fun w => ?_⟩
  push_cast
  linarith [opNorm_mul_sub_mul_le (A := U' w) (B' := V w) (small' w) (runs.opNorm_le w), close w, close' w]

theorem mono (h : Applies H δ m q V) (le : m ≤ m') : Applies H δ m' q V :=
  ⟨h.opNorm_le, h.close.imp fun _ h => ⟨h.1.mono le, h.2⟩⟩

theorem submatrix [Fintype α'] [Fintype β'] (h : Applies H δ m q V) {f : β' → β} {g : α' → α} (hf : f.Injective)
    (hg : g.Injective) : Applies H δ m q fun w => (V w).submatrix f g :=
  have ⟨U, runs, close⟩ := h.close
  ⟨fun w => (opNorm_submatrix_le _ hf hg).trans (h.opNorm_le w), _, runs.submatrix hf hg,
    fun w => (opNorm_submatrix_le (U w - V w) hf hg).trans (close w)⟩

theorem conjTranspose (h : Applies H δ m q V) : Applies H δ m q fun w => (V w)ᴴ :=
  have ⟨U, runs, close⟩ := h.close
  ⟨by simpa using h.opNorm_le, _, runs.conjTranspose, by simpa only [← conjTranspose_sub, opNorm_conjTranspose] using close⟩

theorem controlled [DecidableEq γ] {V : γ → W → Matrix β α ℂ} (fits : Fits γ a) (h : ∀ x, Applies H δ m q (V x)) :
    Applies H δ (a + m) q fun w => controlled (V · w) := by
  choose U runs close using fun x => (h x).close
  refine ⟨fun w => opNorm_controlled_le zero_le_one fun x => (h x).opNorm_le w, _, .controlled fits runs, fun w => ?_⟩
  refine le_of_eq_of_le (congrArg opNorm ?_) (opNorm_controlled_le (mul_nonneg q.cast_nonneg δ.coe_nonneg) (close · w))
  ext p r
  by_cases same : p.1 = r.1 <;> simp [controlled_apply, same]

end Applies

/-! ## States -/

/-- Eve prepares the vector `ψ w`. -/
def Prepares (H : W → X → Y) (δ : NNReal) (m q : ℕ) (ψ : W → Ket β) : Prop := Applies H δ m q fun w => column (ψ w)

namespace Prepares
variable {ψ ψ' : W → Ket α}

theorem const {ψ : Ket α} (h : ‖ψ‖₂ ≤ 1) : Prepares H δ m 0 fun _ => ψ := Applies.const ((opNorm_column_le ψ).trans h)

theorem apply {V : W → Matrix β α ℂ} (h : Prepares H δ m q ψ) (hV : Applies H δ m q' V) :
    Prepares H δ m (q + q') fun w => V w *ᵥ ψ w := Applies.andThen h hV

/-- Idle queries pay for a further error. -/
theorem of_close [Inhabited X] (h : Prepares H δ m q ψ) (small : ∀ w, ‖ψ' w‖₂ ≤ 1) (near : ∀ w, ‖ψ w - ψ' w‖₂ ≤ q' * (δ : ℝ)) :
    Prepares H δ m (q' + q) ψ' := by
  obtain ⟨U, runs, close⟩ := h.close
  refine ⟨fun w => (opNorm_column_le _).trans (small w), U, ((Runs.idle q').andThen runs).congr (by simp), fun w => ?_⟩
  have : (column (ψ w) - column (ψ' w)).opNorm ≤ q' * (δ : ℝ) := (opNorm_column_le (ψ w - ψ' w)).trans (near w)
  push_cast
  linarith [opNorm_sub_le_add_sub (U w) (column (ψ w)) (column (ψ' w)), close w]

end Prepares

/-! ## Distributions and values -/

/-- Eve prepares a state that would give a sample of `μ w` if it were measured. -/
def Samples (H : W → X → Y) (δ : NNReal) (m q : ℕ) (μ : W → Law β) : Prop :=
  ∃ ψ, Prepares H δ m q ψ ∧ ∀ w b, ‖ψ w b‖ ^ 2 = (μ w).mass b

/-- Eve computes `f w` and leaves nothing else behind. -/
abbrev Computes (H : W → X → Y) (δ : NNReal) (m q : ℕ) (f : W → β) : Prop := Samples H δ m q fun w => .pure (f w)

namespace Samples
variable {μ μ' : W → Law α}

theorem congr (h : Samples H δ m q μ) (eq : ∀ w, μ' w = μ w) : Samples H δ m q μ' := funext eq ▸ h

theorem const (μ : Law α) : Samples H δ m 0 fun _ => μ := by
  have born (b : α) : ‖((√(μ.mass b) : ℝ) : ℂ)‖ ^ 2 = μ.mass b := by simp [Real.sq_sqrt (μ.mass_nonneg b)]
  exact ⟨_, .const (IsState.norm₂_eq (by simp only [IsState, normSq, born, μ.sum_mass])).le, fun _ => born⟩

theorem mono [Inhabited X] (h : Samples H δ m q μ) (hm : m ≤ m') (hq : q ≤ q') : Samples H δ m' q' μ := by
  obtain ⟨ψ, h, born⟩ := h
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le' hq
  refine ⟨ψ, Applies.mono (h.of_close (fun w => ?_) fun w => ?_) hm, born⟩
  · exact (IsState.norm₂_eq (by simp only [IsState, normSq, born, Law.sum_mass])).le
  · simpa using mul_nonneg extra.cast_nonneg δ.coe_nonneg

theorem rename (h : Samples H δ m q μ) (e : α ≃ β) : Samples H δ m q fun w => (μ w).map e := by
  obtain ⟨ψ, h, born⟩ := h
  refine ⟨fun w b => ψ w (e.symm b), Applies.submatrix h e.symm.injective Function.injective_id, fun w b => ?_⟩
  rw [born, ← Law.mass_map_of_injective _ e.injective, e.apply_symm_apply]

/-- She keeps one sample while she draws another that depends on it. -/
theorem bind {ν : α → W → Law β} (h : Samples H δ (a + m) q μ) (keep : Fits α a) (next : ∀ x, Samples H δ m q' (ν x)) :
    Samples H δ (a + m) (q + q') fun w => (μ w).bind fun x => (ν x w).map (x, ·) := by
  classical
  obtain ⟨ψ, h, born⟩ := h
  choose φ next born' using next
  refine ⟨_, h.apply ((Applies.controlled keep next).submatrix Function.injective_id (Prod.mk_left_injective ())),
    fun w ⟨x, y⟩ => ?_⟩
  rw [Law.mass_twoStep, ← born, ← born']
  simp [mulVec, dotProduct, controlled_apply, column, mul_pow, mul_comm]

/-- She draws `k` independent samples, one after the other. -/
theorem tuple [Inhabited X] {k : ℕ} {μ : Fin k → W → Law α} (keep : Fits α a) (h : ∀ i, Samples H δ m q (μ i)) :
    Samples H δ (k * a + m) (k * q) fun w => Law.pi (μ · w) := by
  induction k with
  | zero => exact ((const (.pure Fin.elim0)).congr fun w => Law.pi_of_isEmpty _ _).mono le_rfl (Nat.zero_le _)
  | succ k ih =>
    refine ((((ih fun i => h i.succ).bind (keep.tuple k) fun _ => h 0).rename
      ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => α))).congr fun w => ?_).mono (by gcongr; omega) (Nat.succ_mul k q).ge
    exact (Law.pi_finCons _).trans (Law.bind_comm _ _ _)

/-- **Compute, use, uncompute.** She prepares `φ x` from her sample `x`, and then runs the sampler backwards. -/
theorem uncompute (h : Samples H δ m q μ) (keep : Fits β a) (φ : α → Ket β) (small : ∀ x, ‖φ x‖₂ ≤ 1) :
    Prepares H δ (a + m) (2 * q) fun w b => ∑ x, (μ w).mass x * φ x b := by
  classical
  obtain ⟨ψ, h, born⟩ := h
  have use := (Applies.const (H := H) (δ := δ) (m := a + m) (opNorm_controlled_le zero_le_one fun x =>
    (opNorm_column_le (φ x)).trans (small x))).submatrix Prod.swap_injective (Prod.mk_left_injective ())
  have undo := (Applies.controlled keep fun _ => Applies.conjTranspose h).submatrix
    (Prod.mk_left_injective ()) Function.injective_id
  rw [two_mul]
  refine (((Applies.mono h (Nat.le_add_left m a)).andThen use).andThen undo).congr fun w => ?_
  have mass (x : α) : ((μ w).mass x : ℂ) = (starRingEnd ℂ) (ψ w x) * ψ w x := by rw [← born, Complex.conj_mul']; simp
  ext b
  simp [Matrix.mul_apply, controlled_apply, column, Fintype.sum_prod_type, mass, mul_comm, mul_left_comm, mul_assoc]

/-- **A randomized subroutine that is nearly always right gives a clean one.** -/
theorem computes [Inhabited X] (h : Samples H δ m q μ) (keep : Fits β a) (out : α → β) {f : W → β}
    (right : ∀ w, 2 * (μ w).pr (out · ≠ f w) ≤ δ) : Computes H δ (a + m) (1 + 2 * q) f := by
  classical
  refine ⟨fun w => ket (f w), (h.uncompute keep (fun x => ket (out x)) fun _ => (isState_ket _).norm₂_eq.le).of_close
    (fun _ => (isState_ket _).norm₂_eq.le) fun w => ?_, fun w b => ?_⟩
  · calc _ = ‖∑ x, ((μ w).mass x : ℂ) • (ket (out x) - ket (f w))‖₂ := by
          refine congrArg _ (funext fun b => ?_)
          simp [mul_sub, ← sum_mul, ← Complex.ofReal_sum]
      _ ≤ ∑ x, (μ w).mass x * if out x ≠ f w then 2 else 0 := by
          refine (norm₂_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
          rw [norm₂_smul, Complex.norm_real, Real.norm_of_nonneg ((μ w).mass_nonneg x)]
          refine mul_le_mul_of_nonneg_left ?_ ((μ w).mass_nonneg x)
          by_cases same : out x = f w
          · simp [same]
          · rw [ite_eq_left same]
            linarith [norm₂_sub_le (ket (out x)) (ket (f w)), (isState_ket (out x)).norm₂_eq, (isState_ket (f w)).norm₂_eq]
      _ ≤ _ := by rw [← Law.ex_eq_sum_mass, Law.ex_ite]; push_cast; linarith [right w]
  · by_cases same : f w = b <;> simp [Law.mass_pure, ket_apply, same, Ne.symm]

end Samples

namespace Computes
variable {f : W → α} {g : W → β}

/-- One query. -/
theorem ask (x : X) : Computes H δ m 1 (H · x) := by
  refine ⟨fun w => ket (H w x), ?_, fun w y => by by_cases same : H w x = y <;> simp [Law.mass_pure, ket_apply, same, Ne.symm]⟩
  refine (Applies.of_runs ((Runs.query .unit).submatrix (f := fun y => ((x, y), ())) (g := fun _ : Unit => ((x, 0), ()))
    (fun _ _ e => by simpa using e) fun _ _ _ => rfl)).congr fun w => ?_
  ext y
  simp [column, ket_apply, queryBeside_apply, eq_comm (a := (0 : Y)), sub_eq_zero]

theorem bind {g : α → W → β} (h : Computes H δ (a + m) q f) (keep : Fits α a) (next : ∀ x, Computes H δ m q' (g x)) :
    Computes H δ (a + m) (q + q') fun w => (f w, g (f w) w) := Samples.bind h keep next

variable [Inhabited X]

theorem tuple {k : ℕ} {f : Fin k → W → α} (keep : Fits α a) (h : ∀ i, Computes H δ m q (f i)) :
    Computes H δ (k * a + m) (k * q) fun w i => f i w := (Samples.tuple keep h).congr fun _ => (Law.pi_pure _).symm

/-- To forget a part of what she has computed, she must uncompute it. -/
theorem map (h : Computes H δ m q f) (keep : Fits β a) (φ : α → β) (eq : ∀ w, g w = φ (f w)) :
    Computes H δ (a + m) (1 + 2 * q) g := Samples.computes h keep φ fun w => by classical simp [Law.pr_pure, eq]

/-- She multiplies each basis state `x` by a phase that depends on what she computes from `x`. -/
theorem phase [DecidableEq α] {f : α → W → β} (keep : Fits α a) (h : ∀ x, Computes H δ m q (f x)) (sign : α → β → ℂ)
    (unit : ∀ x b, ‖sign x b‖ = 1) : Applies H δ (a + m) (2 * q) fun w => diagonal fun x => sign x (f x w) := by
  classical
  have each (x : α) := Applies.mono (Samples.uncompute (h x) (.unit (a := 0)) (fun b _ => sign x b) fun b => by
    simp [norm₂_eq_sqrt, normSq, unit]) (zero_add m).le
  refine ((Applies.controlled keep each).submatrix (Prod.mk_left_injective ()) (Prod.mk_left_injective ())).congr fun w => ?_
  ext
  simp [controlled_apply, column, diagonal_apply, Law.mass_pure, apply_ite ((↑) : ℝ → ℂ)]

end Computes
end SmallMemory.Attacks.Grover
