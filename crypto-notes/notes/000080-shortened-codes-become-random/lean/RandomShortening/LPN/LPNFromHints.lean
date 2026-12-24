import Shared.Cryptography.Noise.UniformMatrices
import Shared.Algebra.Counting.RandomMatrix
import Shared.Probability.Birthday
import Shared.Probability.Part
import RandomShortening.LPN.Binomial
import RandomShortening.LPN.Kernels
import RandomShortening.Bias.Balanced

/-!
# A decoder with hints solves LPN (Proposition 3.1(b))

A random system is balanced, and often has at most `μ L` errors, so the decoder solves a constant fraction of random
systems. By averaging, it still does when its random bits, the revealed positions and the equations at those positions are
fixed. The other equations can then be made from an instance of LPN, by adding `k₀ - k` unknowns whose values we choose.
-/

noncomputable section

namespace RandomShortening

open Complexity Cryptography Filter Matrix

namespace LPN

variable {α : Type} {b k k₀ L T : ℕ} {μ : ℝ}

/-- Our own entries at the revealed positions, and the given ones elsewhere. -/
def mix (revealed : Fin b → Fin L) (own given : Fin L → α) : Fin L → α :=
  fun i => if ∃ j, revealed j = i then own i else given i

/-- A mix of two independent samples is again such a sample. -/
theorem ex_mix (revealed : Fin b → Fin L) (ν : Law α) (φ : (Fin L → α) → ℝ) :
    ((ν.iid _).ex fun own => (ν.iid _).ex fun given => φ (mix revealed own given)) = (ν.iid _).ex φ :=
  (Law.ex_comm _ _ _).trans (congrArg (·.ex φ) (Law.pi_resample (fun _ => ν) fun i => ∃ j, revealed j = i))

theorem isProj_mix [Bits α] (revealed : Fin b → Fin L) (own : Fin L → α) : IsProj (mix revealed own) :=
  IsProj.pi fun i => IsProj.ite _ (IsProj.const _) (IsProj.apply i)

/-- The chance that `decode` finds a uniform message, when the rows are `A` and the errors are `e`. -/
def decodeChance (decode : System L k₀ × (Fin b → Str L × F2) → Str k₀) (revealed : Fin b → Fin L) (A : Fin L → Str k₀)
    (e : Str L) : ℝ :=
  (unif (Str k₀)).pr fun x => decode ((of A, of A *ᵥ x + e), hints (of A *ᵥ x) revealed) = x

/-- A decoder for every balanced system, with its best random bits, solves a constant fraction of random systems. -/
theorem exists_average_decoder [NeZero L] {r : ℕ} {coins : Law (Str r)} (h : DecodesWithHints coins k k₀ L μ T) :
    ∃ decode, HasCirc decode T ∧
      (unif (Matrix (Fin L) (Fin k₀) F2)).pr Balanced * (bernoulliBits (Fin L) μ).pr (hammingNorm · ≤ μ * L) ≤
        2 * (unif (Fin (k₀ - k) → Fin L)).ex fun revealed => (unif (Fin L → Str k₀)).ex fun A =>
          (bernoulliBits (Fin L) μ).ex (decodeChance decode revealed A) := by
  obtain ⟨solve, size, solves⟩ := h
  let decode (bits : Str r) (a : System L k₀ × (Fin (k₀ - k) → Str L × F2)) := solve (a.1, a.2, bits)
  let systems := (unif (Fin L → Str k₀)).prod (bernoulliBits (Fin L) μ)
  obtain ⟨bits, best⟩ := coins.exists_ex_le fun bits =>
    systems.ex fun s => 2 * (unif _).ex fun revealed => decodeChance (decode bits) revealed s.1 s.2
  refine ⟨decode bits, size.comp_proj (by fun_prop), le_trans ?_ (best.trans_eq ?_)⟩
  · rw [← Law.pr_prod_and, Law.ex_comm]
    refine systems.pr_le_ex (fun _ => Law.ex_nonneg _ _ fun _ => mul_nonneg zero_le_two
      (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)) fun (A, e) ⟨balanced, few⟩ => ?_
    have half := (unif (Str k₀)).const_le_ex fun x => solves (of A) (of A *ᵥ x + e) x balanced
      (by simpa [hammingDist_eq_hammingNorm_sub] using few)
    rw [← Law.pr_prod _ _ fun w : Str k₀ × _ × _ => decode w.2.2 ((of A, of A *ᵥ w.1 + e), hints (of A *ᵥ w.1) w.2.1) = w.1,
      Law.pr_prod', Law.ex_prod'] at half
    rw [Law.ex_const_mul, ← div_le_iff₀' two_pos]
    exact le_trans (by norm_num) half
  · rw [Law.ex_const_mul, Law.ex_comm]
    rfl

/-- Uniform rows at `k₀ - k` random positions are linearly independent, unless a position repeats or with chance `2⁻ᵏ`. -/
theorem pr_uniform_rows_dependent [NeZero L] (le : k ≤ k₀) :
    ((unif (Fin (k₀ - k) → Fin L)).ex fun revealed =>
      (unif (Fin L → Str k₀)).pr fun A => ¬LinearIndependent F2 fun j => A (revealed j)) ≤
      1 / 2 ^ k + (k₀ : ℝ) ^ 2 / L := by
  refine (Law.ex_le_add_pr _ (c := 1 / 2 ^ k) (bad := fun revealed => ¬Function.Injective revealed) (by positivity)
    (fun _ => Law.pr_le_one _ _) fun revealed distinct => ?_).trans (add_le_add le_rfl (pr_not_injective.trans ?_))
  · rw [pr_unif_comp (law_restrict (not_not.1 distinct)) fun R => ¬LinearIndependent F2 R]
    refine pr_not_linearIndependent_le.trans_eq ?_
    simp only [ZMod.card, Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Nat.cast_ofNat]
    rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, Nat.sub_add_cancel le, one_mul]
  · rw [Fintype.card_fin, Fintype.card_fin]
    gcongr
    exact Nat.sub_le _ _

/-- The revealed positions, and the equations there, can be fixed so that their rows are linearly independent. -/
theorem exists_own_equations [NeZero L] (le : k ≤ k₀) (decode : System L k₀ × (Fin (k₀ - k) → Str L × F2) → Str k₀) {ε : ℝ}
    (nonneg : 0 ≤ ε) (often : ε + (1 / 2 ^ k + (k₀ : ℝ) ^ 2 / L) < (unif (Fin (k₀ - k) → Fin L)).ex fun revealed =>
      (unif (Fin L → Str k₀)).ex fun A => (bernoulliBits (Fin L) μ).ex (decodeChance decode revealed A)) :
    ∃ revealed A₁ e₁, (LinearIndependent F2 fun j => A₁ (revealed j)) ∧
      ε ≤ (unif (Fin L → Str k₀)).ex fun A => (bernoulliBits (Fin L) μ).ex fun e =>
        decodeChance decode revealed (mix revealed A₁ A) (mix revealed e₁ e) := by
  by_contra none
  refine often.not_ge (le_trans ?_ (add_le_add le_rfl (pr_uniform_rows_dependent le)))
  rw [← Law.ex_const (unif (Fin (k₀ - k) → Fin L)) ε, ← Law.ex_add]
  refine Law.ex_mono _ fun revealed => ?_
  rw [unif_fun, ← ex_mix revealed, ← unif_fun]
  refine Law.ex_le_add_pr _ nonneg (fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _)
    fun A₁ independent => ?_
  simp only [bernoulliBits, ← ex_mix revealed _ (decodeChance decode revealed _)]
  rw [Law.ex_comm]
  exact Law.ex_le_const _ fun e₁ => le_of_not_ge fun h => none ⟨revealed, A₁, e₁, not_not.1 independent, h⟩

section Embedding

variable (decode : System L k₀ × (Fin b → Str L × F2) → Str k₀) (revealed : Fin b → Fin L) (A₁ : Fin L → Str k₀)
variable (e₁ : Str L) (D : Matrix (Fin k) (Fin k₀) F2) (padding : Matrix (Fin L) (Fin k₀) F2) (x₀ : Str k₀)

/-- The LPN solver. The secret is to be `D (x - x₀)`, and `padding` holds the coefficients of the new unknowns. -/
def embed (sample : Matrix (Fin L) (Fin k) F2 × Str L) : Str k :=
  let A := sample.1 * D + padding
  let system := (of (mix revealed A₁ A), mix revealed (of A₁ *ᵥ x₀ + e₁) (A *ᵥ x₀ + sample.2))
  D *ᵥ (decode (system, hints (of A₁ *ᵥ x₀) revealed) - x₀)

/-- The solver calls the decoder once. -/
theorem hasCirc_embed (size : HasCirc decode T) (hk : k ≤ L) (hk₀ : k₀ ≤ L) (large : 20 ≤ L) :
    HasCirc (embed decode revealed A₁ e₁ D padding x₀) (T + L ^ 4) := by
  have ring := ringCirc_F2
  have le {m : ℕ} (h : m ≤ L) : Fintype.card (Fin m) ≤ L := by rwa [Fintype.card_fin]
  have const {β : Type} [Bits β] (c : β) : HasCirc (fun _ : Matrix (Fin L) (Fin k) F2 × Str L => c) 0 :=
    (IsProj.const c).hasCirc
  have A := ring.matrixAdd (le le_rfl) (le hk₀)
    (ring.matrixMul (le le_rfl) (le hk) (le hk₀) (IsProj.id.fst.hasCirc (s := 0)) (const D)) (const padding)
  have system := ((isProj_mix revealed A₁).comp_circ A).prodMk ((isProj_mix revealed (of A₁ *ᵥ x₀ + e₁)).comp_circ
    (ring.addVec (ring.mulVec A (const x₀)) (IsProj.id.snd.hasCirc (s := 0))))
  have x := size.comp (system.prodMk (const (hints (of A₁ *ᵥ x₀) revealed)))
  refine (ring.mulVec (const D) (ring.subVec x (const x₀))).mono ?_
  have power (i : ℕ) (h : i ≤ 3) : L ^ i ≤ L ^ 3 := Nat.pow_le_pow_right (by omega) h
  simp only [Fintype.card_fin]
  linarith [power 1 (by decide), power 2 (by decide), Nat.mul_le_mul hk hk₀, Nat.mul_le_mul_left L hk₀,
    Nat.mul_le_mul_right (L ^ 3) large]

/-- If the decoder finds `x₀ + v`, where only the old unknowns see `v`, then the solver finds the secret `D v`. -/
theorem embed_eq {v : Str k₀} (hidden : ∀ j, A₁ (revealed j) ⬝ᵥ v = 0) (unpadded : padding *ᵥ v = 0)
    (G : Matrix (Fin L) (Fin k) F2) (e : Str L) :
    let A := of (mix revealed A₁ (G * D + padding))
    decode ((A, A *ᵥ (x₀ + v) + mix revealed e₁ e), hints (A *ᵥ (x₀ + v)) revealed) = x₀ + v →
      embed decode revealed A₁ e₁ D padding x₀ (G, G *ᵥ D *ᵥ v + e) = D *ᵥ v := by
  intro A found
  have codeword : A *ᵥ (x₀ + v) = mix revealed (of A₁ *ᵥ x₀) ((G * D + padding) *ᵥ x₀ + G *ᵥ D *ᵥ v) := by
    rw [show G *ᵥ D *ᵥ v = (G * D + padding) *ᵥ v by rw [add_mulVec, unpadded, add_zero, mulVec_mulVec], ← mulVec_add]
    funext i
    show mix revealed A₁ (G * D + padding) i ⬝ᵥ (x₀ + v) = _
    unfold mix
    split_ifs with own
    · obtain ⟨j, rfl⟩ := own
      rw [dotProduct_add, hidden, add_zero]
      rfl
    · rfl
  have sides : A *ᵥ (x₀ + v) + mix revealed e₁ e =
      mix revealed (of A₁ *ᵥ x₀ + e₁) ((G * D + padding) *ᵥ x₀ + (G *ᵥ D *ᵥ v + e)) := by
    funext i
    simp only [codeword, mix, Pi.add_apply, ite_add_ite, add_assoc]
  have same_hints : hints (A *ᵥ (x₀ + v)) revealed = hints (of A₁ *ᵥ x₀) revealed :=
    funext fun j => congrArg (Prod.mk _) ((congrFun codeword _).trans (ite_eq_left ⟨j, rfl⟩))
  rw [sides, same_hints] at found
  exact congrArg (D *ᵥ ·) (sub_eq_of_eq_add' found)

/-- With uniform padding and a uniform `x₀`, the decoder sees a uniform system with a uniform solution. -/
theorem solvesLPN_of_embed (size : HasCirc decode T) (sizes : b + k = k₀) (hk₀ : k₀ ≤ L) (large : 20 ≤ L)
    (independent : LinearIndependent F2 fun j => A₁ (revealed j)) {ε : ℝ}
    (often : ε ≤ (unif (Fin L → Str k₀)).ex fun A => (bernoulliBits (Fin L) μ).ex fun e =>
      decodeChance decode revealed (mix revealed A₁ A) (mix revealed e₁ e)) : SolvesLPN k L μ (T + L ^ 4) ε := by
  let R := of fun j => A₁ (revealed j)
  obtain ⟨C, basis⟩ := exists_isKernelBasis (R := R) independent sizes
  obtain ⟨D, project, inverse⟩ := basis.exists_coordinates
  have uniform : (law fun w : Matrix (Fin L) (Fin b) F2 × Matrix (Fin L) (Fin k) F2 => w.2 * D + w.1 * R) = unif _ := by
    refine Noise.law_additive (fun w w' => ?_) fun A => ⟨(A * Noise.generalizedInverse R, A * C), ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul]
      abel
    · simp only [Matrix.mul_assoc, ← Matrix.mul_add, project, projection, sub_add_cancel, Matrix.mul_one]
  obtain ⟨⟨H, x₀⟩, best⟩ := ((unif (Matrix (Fin L) (Fin b) F2)).prod (unif (Str k₀))).exists_ex_le fun c =>
    (lpn k L μ).planted.pr fun w => embed decode revealed A₁ e₁ D (c.1 * R) c.2 w.1 = w.2
  refine ⟨_, hasCirc_embed decode revealed A₁ e₁ D (H * R) x₀ size (by omega) hk₀ large, often.trans (le_trans ?_ best)⟩
  refine (ex_unif_comp uniform _).ge.trans ?_
  rw [ex_unif_pair, Law.ex_prod]
  refine Law.ex_mono _ fun H => le_of_le_of_eq ?_ (Law.ex_comm (lpn k L μ).planted _ _)
  refine Law.ex_mono _ fun G => (unif (Str k)).const_le_ex fun z => Law.ex_mono (bernoulliBits (Fin L) μ) fun e => ?_
  rw [decodeChance, ← pr_unif_comp (law_add_right (C *ᵥ z))]
  refine Law.pr_mono _ fun x₀ found => ?_
  have := embed_eq decode revealed A₁ e₁ D (H * R) x₀ (congrFun (basis.kills z))
    (by rw [← mulVec_mulVec, basis.kills, mulVec_zero]) G e found
  rwa [mulVec_mulVec z D C, inverse, one_mulVec] at this

end Embedding

end LPN

open LPN in
/-- **Proposition 3.1(b).** -/
theorem lpnFromHints : LPNFromHints := by
  obtain ⟨k₁, balanced⟩ := eventually_atTop.1 (eventually_pr_balanced (by norm_num : (0 : ℝ) < 1 / 100))
  refine ⟨4, eventually_atTop.2 ⟨k₁ + 100, fun k large μ rate k₀ le L _ long T r coins decoder => ?_⟩⟩
  have square : 100 * k₀ ^ 2 ≤ L :=
    calc _ ≤ k₀ ^ 3 * k₀ ^ 2 := Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by decide) k₀))
      _ = k₀ ^ 5 := by ring
      _ ≤ L := by omega
  have := Nat.le_self_pow two_ne_zero k₀
  have nonneg : 0 ≤ μ := le_trans (by positivity) rate.1
  have many : 100 ≤ L * μ := le_trans
    (by rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.2 (by omega))]; exact_mod_cast (by omega : 100 * k ≤ L))
    (mul_le_mul_of_nonneg_left rate.1 L.cast_nonneg)
  have few := quarter_le_pr_binomial (n := Fintype.card (Fin L)) nonneg (by linarith [rate.2]) (by simpa using many)
  rw [← bernoulli_map_hammingNorm nonneg (by linarith [rate.2]), Law.pr_map, Fintype.card_fin, mul_comm] at few
  have valid := mul_le_mul (balanced k₀ (by omega) L long).le few (by norm_num) (Law.pr_nonneg _ _)
  have dependent : (1 : ℝ) / 2 ^ k ≤ 1 / 2 ^ 7 := by gcongr; norm_num; omega
  have repeated : (k₀ : ℝ) ^ 2 / L ≤ 1 / 100 := by
    rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos L))]
    linarith [show (100 : ℝ) * k₀ ^ 2 ≤ L by exact_mod_cast square]
  obtain ⟨decode, size, average⟩ := exists_average_decoder decoder
  obtain ⟨revealed, A₁, e₁, independent, often⟩ :=
    exists_own_equations (μ := μ) le decode (ε := 1 / 10) (by norm_num) (by linarith)
  exact solvesLPN_of_embed decode revealed A₁ e₁ size (by omega) (by omega) (by omega) independent often

end RandomShortening
