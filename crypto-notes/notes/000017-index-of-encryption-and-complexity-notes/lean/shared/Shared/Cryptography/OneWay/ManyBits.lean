import Shared.Cryptography.OneWay.GoldreichLevin

/-!
# Many hard-core bits

A string that is hard to find stays so when a few of its inner products are revealed, since they could have been guessed.
So Goldreich–Levin applies to each inner product in turn.
-/

noncomputable section
namespace Cryptography
open Complexity Finset Function

variable {Ω Y B ι : Type} [Bits Y] {L s M : ℕ} {ε : ℝ} {μ : Law Ω}

/-- The entries of `z` before position `i`, followed by zeros. -/
def entriesBefore [Zero B] (i : ℕ) (z : Fin L → B) : Fin L → B := fun j => if j.val < i then z j else 0

/-- One entry of a uniform table may be drawn afresh. -/
theorem unif_bind_update {κ α : Type} [Finite κ] [DecidableEq κ] [Finite B] [Nonempty B] (i : κ) (f : (κ → B) → Law α) :
    (unif (κ → B)).bind f = (unif (κ → B)).bind fun u => (unif B).bind fun b => f (update u i b) := by
  rw [unif_fun]
  exact congrArg (·.bind f) (Law.pi_resample_one (fun _ : κ => unif B) i).symm

/-- A list of blocks is pseudorandom if each block is pseudorandom given the earlier ones. -/
theorem pseudorandomGiven_of_blocks [Bits B] [Finite B] [Zero B] {y : Ω → Y} {z : Ω → Fin L → B}
    (h : ∀ i : Fin L, PseudorandomGiven (μ.map fun ω => ((y ω, entriesBefore i (z ω)), z ω i)) s ε) :
    PseudorandomGiven (μ.map fun ω => (y ω, z ω)) s (L * ε) := by
  let H (t : ℕ) : Law (Y × (Fin L → B)) :=
    (unif (Fin L → B)).bind fun u => μ.map fun ω => (y ω, fun j => if j.val < t then z ω j else u j)
  have step (i : Fin L) : H (i + 1) ≈[s, ε] H i := by
    simp only [H]
    conv_rhs => rw [unif_bind_update i]
    refine Indist.bind _ fun u => ?_
    convert Indist.map_proj (h i)
      (f := fun p => (p.1.1, fun j : Fin L => if j.val < i then p.1.2 j else if j = i then p.2 else u j))
      (by fun_prop) using 1
    · refine μ.map_congr fun ω => Prod.ext rfl (funext fun j => ?_)
      simp only [entriesBefore]
      grind
    · refine (Law.bind_comm _ _ _).trans ?_
      simp only [Law.prod, Law.bind_map, Law.map_map, Law.map_bind, Law.bind_pure_comp]
      refine μ.bind_congr fun ω => Law.map_congr _ fun b => congrArg (Prod.mk _) (funext fun j => ?_)
      simp only [entriesBefore, update_apply]
      grind
  convert (Indist.chain (H := H) (n := L) fun i hi => (step ⟨i, hi⟩).symm).symm using 1
  have last : H L = μ.map fun ω => (y ω, z ω) := by simp [H]
  have first : H 0 = (μ.map y).prod (unif _) := by
    simp only [H, Nat.not_lt_zero, ite_false]
    exact Law.bind_comm _ μ fun u ω => Law.pure (y ω, u)
  rw [last, first]
  rfl

/-- Revealing the bits from position `a` to position `b` raises the chance of success by a factor `2 ^ (b - a)` at most. -/
theorem pr_revealed_le (z : Ω → Str L) (a b : ℕ) (E : Ω → Str L → Prop) (h : ∀ t, μ.pr (E · t) ≤ ε) :
    (μ.pr fun ω => E ω fun j => if a ≤ j.val ∧ j.val < b then z ω j else 0) ≤ 2 ^ (b - a) * ε := by
  let fill (t : Str (b - a)) : Str L := fun j => if h : a ≤ j.val ∧ j.val < b then t ⟨j - a, by omega⟩ else 0
  refine (μ.pr_mono fun ω hω => ?_).trans ((μ.pr_exists_le_card_mul_const fun t => h (fill t)).trans_eq (by simp))
  refine ⟨fun i => if h : a + i.val < L then z ω ⟨a + i, h⟩ else 0, ?_⟩
  convert hω using 2 with j
  by_cases hj : a ≤ j.val ∧ j.val < b
  · simp [fill, hj, Nat.add_sub_cancel' hj.1]
  · simp only [fill, dite_eq_right hj, ite_eq_right hj]

theorem pr_entriesBefore_le (z : Ω → Str L) (i : ℕ) (E : Ω → Str L → Prop) (h : ∀ t, μ.pr (E · t) ≤ ε) :
    (μ.pr fun ω => E ω (entriesBefore i (z ω))) ≤ 2 ^ i * ε := by
  unfold entriesBefore
  simpa using pr_revealed_le z 0 i E h

variable [Fintype ι] [DecidableEq ι]

/-- Bit number `j` is the inner product of the public row `R j` with the string `x j`. If the earlier bits do not reveal
`x i` on the event `good`, then bit number `i` may be replaced by a fresh one on this event. -/
theorem indist_next_dotProduct {y : Ω → Y} {x : Fin L → Ω → ι → F2} {good : Ω → Prop} [DecidablePred good] (i : Fin L)
    (hM : 0 < M) (hard : ∀ (R : Fin L → ι → F2) (A : Y × Str L → ι → F2), HasCirc A (glSize (Fintype.card ι) s M) →
      (μ.pr fun ω => good ω ∧ A (y ω, entriesBefore i fun j => R j ⬝ᵥ x j ω) = x i ω) ≤ ε) :
    ((unif (Fin L → ι → F2)).bind fun R => μ.map fun ω =>
        (((y ω, R), entriesBefore i fun j => R j ⬝ᵥ x j ω), R i ⬝ᵥ x i ω)) ≈[s, glError (Fintype.card ι) M ε]
      (unif (Fin L → ι → F2)).bind fun R => μ.bind fun ω => law fun u : F2 =>
        (((y ω, R), entriesBefore i fun j => R j ⬝ᵥ x j ω), if good ω then u else R i ⬝ᵥ x i ω) := by
  conv_lhs => rw [unif_bind_update i]
  conv_rhs => rw [unif_bind_update i]
  refine Indist.bind _ fun R => ?_
  have earlier (r : ι → F2) (ω : Ω) :
      (entriesBefore i fun j => update R i r j ⬝ᵥ x j ω) = entriesBefore i fun j => R j ⬝ᵥ x j ω := by
    funext j
    simp only [entriesBefore, update_apply]
    grind
  simp only [earlier, update_self]
  convert (indist_dotProduct_on hM (hard R)).map_proj
    (f := fun p => (((p.1.1.1, update R i p.1.2), p.1.1.2), p.2)) (by fun_prop) using 1
  all_goals exact Law.bind_comm _ _ _

/-- **Goldreich–Levin for `k` bits.** The price is a factor `2 ^ k` in the hardness. -/
theorem Unpredictable.mulVec {μ : Law (Y × (ι → F2))} (h : Unpredictable μ (glSize (Fintype.card ι) s M) ε) (hM : 0 < M)
    (k : ℕ) : PseudorandomGiven (μ.bind fun p => law fun R : Matrix (Fin k) ι F2 => ((p.1, R), R.mulVec p.2)) s
      (k * glError (Fintype.card ι) M (2 ^ k * ε)) := by
  have nonneg : 0 ≤ ε := (Law.pr_nonneg _ _).trans (h _ (IsProj.const 0).hasCirc)
  have swap : (μ.bind fun p => law fun R : Matrix (Fin k) ι F2 => ((p.1, R), R.mulVec p.2)) =
      ((unif (Fin k → ι → F2)).prod μ).map fun ω => ((ω.2.1, ω.1), fun j => ω.1 j ⬝ᵥ ω.2.2) :=
    μ.bind_comm (unif (Fin k → ι → F2)) fun p R => Law.pure ((p.1, R), fun j => R j ⬝ᵥ p.2)
  rw [swap]
  refine pseudorandomGiven_of_blocks (Y := Y × (Fin k → ι → F2)) fun i => ?_
  refine indist_next_dotProduct (μ := μ) (y := Prod.fst) (x := fun _ => Prod.snd) (good := fun _ => True) i hM
    fun R A hA => ?_
  refine (pr_entriesBefore_le _ i (fun (p : Y × (ι → F2)) t => True ∧ A (p.1, t) = p.2) (ε := ε) fun t => ?_).trans ?_
  · simpa using h (fun v => A (v, t)) (hA.comp_proj (by fun_prop))
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two i.2.le) nonneg

end Cryptography
