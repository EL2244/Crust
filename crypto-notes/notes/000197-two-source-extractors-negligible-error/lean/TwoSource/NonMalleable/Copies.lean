import TwoSource.NonMalleable.Partition

/-!
# It is enough to withstand copies that are distinct sources

These are Steps 1 and 3 in the proof of Theorem 12.2. They hold for any function `E`.
-/

noncomputable section

namespace TwoSource

variable {Ω α β γ : Type} [Finite γ] [Nonempty γ] {E : α → β → γ} {τ L k K : ℕ} {ε : ℝ}
  {μ : Law Ω} {X : Fin (τ + 1) → Ω → α}

open Classical in
/-- The output on a tampered input. If that is the original input, the result is `none`, the paper's `same⋆`. -/
def tampered (E : α → β → γ) (original input : α × β) : Option γ :=
  if input = original then none else some (E input.1 input.2)

/-- The conclusion of Theorem 12.2. For all but `K` strings `y₀`, the output on `(X 0, y₀)` is `ε`-close to uniform
given the outputs on the copies `X 1, …, X τ`, whatever their second inputs are. -/
def Withstands (E : α → β → γ) (μ : Law Ω) (X : Fin (τ + 1) → Ω → α) (K : ℕ) (ε : ℝ) : Prop :=
  ∃ B : Finset β, B.card ≤ K ∧ ∀ y₀ ∉ B, ∀ y : Fin τ → β,
    μ.UniformGiven (fun ω => E (X 0 ω) y₀) (fun ω j => tampered E (X 0 ω, y₀) (X (Fin.succ j) ω, y j)) ε

/-- The same conclusion in the special case where the original `X i₀` has min-entropy `k`, each copy is one of a list of
sources of min-entropy `L` that are never equal, and no tampered input is the original one. -/
def WithstandsDistinctSources (E : α → β → γ) (τ L k K : ℕ) (ε : ℝ) : Prop :=
  ∀ (Ω ι : Type) [Fintype ι] (μ : Law Ω) (X : ι → Ω → α) (i₀ : ι), Fintype.card ι ≤ τ + 1 →
    μ.IsSource (X i₀) k → (∀ i, μ.IsSource (X i) L) → (∀ ω ∈ μ.support, Function.Injective (X · ω)) →
    ∃ B : Finset β, B.card ≤ K ∧ ∀ y₀ ∉ B, ∀ (J : Type) [Fintype J] (i : J → ι) (y : J → β),
      Fintype.card J ≤ τ → (∀ j, (i j, y j) ≠ (i₀, y₀)) →
        μ.UniformGiven (fun ω => E (X i₀ ω) y₀) (fun ω j => E (X (i j) ω) (y j)) ε

/-- Step 3. On a regular piece, discard the constant copies and the duplicates. -/
theorem WithstandsDistinctSources.of_regular (h : WithstandsDistinctSources E τ L k K ε) (hL : L ≤ k)
    (regular : Regular μ X L) (source : μ.IsSource (X 0) k) : Withstands E μ X K ε := by
  classical
  -- The distinct sources among the copies are told apart by their values at any one point `ω₀`.
  obtain ⟨ω₀, h₀⟩ := μ.support_nonempty
  obtain ⟨S, card, mem⟩ : ∃ S : Finset α, S.card ≤ τ + 1 ∧ ∀ x, x ∈ S ↔ ∃ j, μ.IsSource (X j) L ∧ X j ω₀ = x :=
    ⟨(Finset.univ.filter fun j => μ.IsSource (X j) L).image (X · ω₀),
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simp)), by simp⟩
  choose copy sources value using fun x : S => (mem x).1 x.2
  let name (j : Fin (τ + 1)) (hj : μ.IsSource (X j) L) : S := ⟨X j ω₀, (mem _).2 ⟨j, hj, rfl⟩⟩
  have same (j hj) : ∀ ω ∈ μ.support, X (copy (name j hj)) ω = X j ω :=
    fun ω hω => regular.always_or_never ω₀ h₀ ω hω (value (name j hj))
  obtain ⟨B, small, uniform⟩ := h Ω S μ (fun x => X (copy x)) (name 0 (source.mono hL)) (by simpa using card)
    (fun x => (μ.pr_congr_support fun ω hω => by rw [same 0 (source.mono hL) ω hω]).trans_le (source x)) sources
    fun ω hω x x' e => Subtype.ext (by rw [← value x, ← value x']; exact regular.always_or_never ω hω ω₀ h₀ e)
  refine ⟨B, small, fun y₀ hy₀ y => ?_⟩
  refine ((uniform y₀ hy₀ {j : Fin τ // μ.IsSource (X j.succ) L ∧ (X j.succ ω₀, y j) ≠ (X 0 ω₀, y₀)}
    (fun j => name _ j.2.1) (fun j => y j) ((Fintype.card_subtype_le _).trans (by simp))
    fun j e => j.2.2 (congrArg (Prod.map Subtype.val id) e)).congr
    fun ω hω => by rw [same 0 (source.mono hL) ω hω]).of_determined fun ω hω ω' hω' e => funext fun j => ?_
  -- Every other tampered output is a constant.
  have original {ω} (hω : ω ∈ μ.support) : (X j.succ ω, y j) = (X 0 ω, y₀) ↔ (X j.succ ω₀, y j) = (X 0 ω₀, y₀) := by
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact and_congr_left' ⟨regular.always_or_never ω hω ω₀ h₀, regular.always_or_never ω₀ h₀ ω hω⟩
  unfold tampered
  by_cases hj : (X j.succ ω₀, y j) = (X 0 ω₀, y₀)
  · rw [ite_eq_left ((original hω).2 hj), ite_eq_left ((original hω').2 hj)]
  rw [ite_eq_right (mt (original hω).1 hj), ite_eq_right (mt (original hω').1 hj)]
  rcases regular.constant_or_source j.succ with ⟨x, constant⟩ | entropy
  · rw [constant ω hω, constant ω' hω']
  · simpa only [same _ _ ω hω, same _ _ ω' hω', Option.some.injEq] using congrFun e ⟨j, entropy, hj⟩

/-- Step 1. For arbitrary copies, split the space into at most `2 ^ a` regular pieces, at the cost of `a` bits of
min-entropy. -/
theorem WithstandsDistinctSources.withstands (h : WithstandsDistinctSources E τ L k K ε) (hL : L ≤ k)
    (nonneg : 0 ≤ ε) {ν a : ℕ} (ha : ν + (τ + 1) * (τ + 1 + L) ≤ a) (source : μ.IsSource (X 0) (k + a)) :
    Withstands E μ X (2 ^ a * K) (ε + 2⁻¹ ^ ν) := by
  classical
  obtain ⟨N, few, G, rest, partition, sliver, pieces⟩ := exists_partition μ X L ha
  choose B small uniform using fun l => h.of_regular hL (pieces l).2 (source.cond (pieces l).1)
  refine ⟨Finset.univ.biUnion B, ?_, fun y₀ hy₀ y => ?_⟩
  · exact (Finset.card_biUnion_le_card_mul _ _ _ fun l _ => small l).trans (by simpa using Nat.mul_le_mul_right K few)
  · exact (partition.uniformGiven nonneg fun l =>
      uniform l y₀ (fun bad => hy₀ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, bad⟩)) y).mono (by linarith)

theorem Withstands.mono (h : Withstands E μ X K ε) {K' : ℕ} {ε' : ℝ} (hK : K ≤ K') (hε : ε ≤ ε') :
    Withstands E μ X K' ε' :=
  let ⟨B, small, uniform⟩ := h
  ⟨B, small.trans hK, fun y₀ hy₀ y => (uniform y₀ hy₀ y).mono hε⟩

end TwoSource
