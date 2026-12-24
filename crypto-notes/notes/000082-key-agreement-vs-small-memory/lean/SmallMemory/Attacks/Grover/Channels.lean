import SmallMemory.Attacks.Grover.Subroutines
import Shared.Quantum.Mixed.Channels
import Shared.LinearAlgebra.Projections

/-!
# From subroutines to an eavesdropper

Each map of norm at most 1 is one Kraus operator of a channel. Eve applies these channels. Her state then dominates the vector that
the maps alone would give, so every outcome is at least as likely as that vector says.
-/

noncomputable section
namespace SmallMemory.Attacks.Grover
open Matrix Shared.Quantum
open scoped ComplexOrder MatrixOrder

theorem exists_channel_dominating {R : Type} [Fintype R] [DecidableEq R] {K : Op R} (small : K.opNorm ≤ 1) :
    ∃ Φ : Op R → Op R, IsChannel Φ ∧
      ∀ ρ ψ, (ρ - ketbra ψ ψ).PosSemidef → (Φ ρ - ketbra (K *ᵥ ψ) (K *ᵥ ψ)).PosSemidef := by
  obtain ⟨L, rest⟩ : ∃ L : Op R, 1 - Kᴴ * K = Lᴴ * L := posSemidef_iff_eq_conjTranspose_mul_self.1 <| by
    simpa using Matrix.le_iff.1 ((opNorm_le_iff_conjTranspose_mul_self_le zero_le_one).1 small)
  refine ⟨_, isChannel_kraus (K := fun b : Bool => if b then K else L) (by simp [← rest]), fun ρ ψ above => ?_⟩
  have positive : ρ.PosSemidef := by simpa using above.add (posSemidef_ketbra ψ)
  convert (above.mul_mul_conjTranspose_same K).add (positive.mul_mul_conjTranspose_same L) using 1
  simp [Matrix.mul_sub, Matrix.sub_mul, conj_ketbra, sub_add_eq_add_sub]

variable {W X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] {m q : ℕ}

/-- The vector that results from the maps `K 0, …, K q`, with queries between them. -/
def amplitudes (O : X → Y) (start : Register X Y m) (K : ℕ → Op (Register X Y m)) : ℕ → Ket (Register X Y m)
  | 0 => K 0 *ᵥ ket start
  | q + 1 => K (q + 1) *ᵥ queryBeside (Fin (2 ^ m)) O *ᵥ amplitudes O start K q

theorem amplitudes_congr (O : X → Y) (start : Register X Y m) {K K' : ℕ → Op (Register X Y m)} (h : ∀ i ≤ q, K i = K' i) :
    amplitudes O start K q = amplitudes O start K' q := by
  induction q with
  | zero => simp only [amplitudes, h 0 le_rfl]
  | succ q ih => simp only [amplitudes, ih fun i hi => h i (by omega), h _ le_rfl]

theorem Runs.exists_maps {H : W → X → Y} {U : W → Matrix (Register X Y m) Unit ℂ} (h : Runs H m q U) (start : Register X Y m) :
    ∃ K : ℕ → Op (Register X Y m), (∀ i, (K i).opNorm ≤ 1) ∧ ∀ w, amplitudes (H w) start K q = U w *ᵥ ket () := by
  induction q generalizing U with
  | zero =>
    obtain ⟨K, small, eq⟩ := h
    refine ⟨fun _ => K * (column (ket start))ᴴ, fun _ => opNorm_mul_le_one small ?_, fun w => ?_⟩
    · simpa only [opNorm_conjTranspose, (isState_ket start).norm₂_eq] using opNorm_column_le (ket start)
    · simp [amplitudes, eq, Matrix.mul_apply, column]
  | succ q ih =>
    obtain ⟨last, before, small, h, eq⟩ := h
    obtain ⟨K, small', earlier⟩ := ih h
    refine ⟨fun i => if i ≤ q then K i else last, fun i => by dsimp only; split_ifs; exacts [small' i, small], fun w => ?_⟩
    rw [amplitudes, amplitudes_congr (H w) start (K' := K) fun i hi => ite_eq_left hi, earlier, eq, ite_eq_right (by omega)]
    simp only [mulVec_mulVec]

/-- A subroutine for each view makes an eavesdropper, who errs with probability at most `2 q δ`. -/
theorem exists_eavesdropper [Inhabited X] {View : Type} {W : View → Type} {H : ∀ v, W v → X → Y} {f : ∀ v, W v → Y} {δ : NNReal}
    (h : ∀ v, Computes (H v) δ m q (f v)) :
    ∃ E : Eavesdropper X Y View Y, E.queries = q ∧ Fits E.Work m ∧ ∀ v w, 1 - 2 * (q * (δ : ℝ)) ≤ E.prob (H v w) v (f v w) := by
  choose ψ prepares born using h
  choose U runs close using fun v => (prepares v).close
  -- She leaves her output in the answer register.
  let write (y : Y) : Register X Y m := ((default, y), ⟨0, m.two_pow_pos⟩)
  have injective : write.Injective := fun _ _ e => congrArg (·.1.2) e
  choose K small maps using fun v =>
    Runs.exists_maps (q := q) ((runs v).andThen (.const (opNorm_le_one_of_isometry (isIsometry_basisMap injective)))) (write 0)
  choose Φ channel dominates using fun v i => exists_channel_dominating (small v i)
  let E : Eavesdropper X Y View Y :=
    { Work := Fin (2 ^ m), Coins := Unit, coins := .pure (), queries := q, start := write 0
      channel := fun v _ => Φ v, isChannel := fun v _ => channel v, output := (·.1.2) }
  refine ⟨E, rfl, .fin, fun v w => ?_⟩
  let φ := amplitudes (H v w) (write 0) (K v)
  let ρ : ℕ → Op (Register X Y m) := E.state (H v w) v ()
  have above (i : ℕ) : (ρ i - ketbra (φ i) (φ i)).PosSemidef := by
    induction i with
    | zero => exact dominates v 0 (ketbra (ket (write 0)) (ket (write 0))) _ (by simpa using PosSemidef.zero)
    | succ i ih =>
      have queried := ih.mul_mul_conjTranspose_same (queryBeside (Fin (2 ^ m)) (H v w))
      rw [Matrix.mul_sub, Matrix.sub_mul, conj_ketbra] at queried
      exact dominates v (i + 1) _ _ queried
  have large : 1 - q * (δ : ℝ) ≤ ‖U v w (f v w) ()‖ := by
    have one : ‖ψ v w (f v w)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simp [born, Law.mass_pure])
    have near : ‖U v w (f v w) () - ψ v w (f v w)‖ ≤ q * (δ : ℝ) := (norm_apply_le_opNorm (U v w - _) _ ()).trans (close v w)
    linarith [norm_sub_norm_le (ψ v w (f v w)) (U v w (f v w) ()), norm_sub_rev (ψ v w (f v w)) (U v w (f v w) ())]
  calc 1 - 2 * (q * (δ : ℝ)) ≤ ‖U v w (f v w) ()‖ ^ 2 := by linarith [sq_nonneg (‖U v w (f v w) ()‖ - 1)]
    _ = outcomeProb (φ q) (· = write (f v w)) := by
        rw [outcomeProb_single, show φ q = _ from maps v w, ← mulVec_mulVec, basisMap_mulVec_image injective, mulVec_ket]
    _ ≤ outcomeProb (φ q) (·.1.2 = f v w) := outcomeProb_mono _ fun r e => e ▸ rfl
    _ ≤ expectation (proj (·.1.2 = f v w)) (ρ q) := by
        rw [← expectation_proj_ketbra]
        exact expectation_mono_right (isProjection_proj _).posSemidef (above q)

end SmallMemory.Attacks.Grover
