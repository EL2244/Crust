import ShannonKEM.Quantum.Simulation.TagEnds
/-!
# What freezing keeps

The hash function of a run gives the same changes to the rows as the constant `H₀`, and the same chain sums
and pre-keys for the challenges. Yet if `H₀` is drawn at random, it is exactly a random function.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params
variable {P : Params} {S u : ℕ} {split : Fin u ⊕ Fin P.m ≃ Fin 1088} {seed : Seed}
  {xs : Fin S → P.Point} {x₀ : P.Point} {H₀ R : P.Hash} {G : Pads P u} {q : Bits P.HashInput}

theorem not_isFrozen (use : useOf q = 6) (o) : ¬ IsFrozen seed xs x₀ H₀ q o := by
  rintro (row | ⟨_, -, ⟨-, rfl⟩ | rfl⟩ | ⟨-, _, rfl⟩)
  · exact absurd (use.symm.trans row.1.1) (by decide)
  all_goals simp [coinsInput, masksInput] at use

theorem freeze_rows (q) (h : IsRowInput seed q) : freeze seed xs x₀ H₀ R q = H₀ q :=
  funext fun _ => ite_eq_left (.inl h)

theorem freeze_stream (h : IsStreamInput seed x₀ H₀ q) : freeze seed xs x₀ H₀ R q = H₀ q :=
  funext fun _ => ite_eq_left (.inr (.inl h))

variable (chain : 0 < P.κ ∧ P.κ ≤ 2 ^ 13)
include chain

theorem chainSum_freeze (s : Fin S) :
    chainSum (freeze seed xs x₀ H₀ R) seed (xs s) = chainSum H₀ seed (xs s) := by
  rw [chainSum_congr (H := freeze seed xs x₀ H₀ R) (H' := withSums seed xs (chainSum H₀ seed) R)
      fun _ use => funext fun o => ite_eq_right (not_isFrozen use o),
    chainSum_withSums chain s (isShort_chainSum H₀ seed _)]

theorem coinsInput_freeze (s : Fin S) (block) :
    coinsInput seed (freeze seed xs x₀ H₀ R) (xs s) block = coinsInput seed H₀ (xs s) block := by
  rw [coinsInput, chainSum_freeze chain, coinsInput]

/-- **The pre-keys of the challenges are the same in all runs.** -/
theorem preKey_frozen (Δ y) (s : Fin S) :
    preKey (addToRows (changeTags split seed (freeze seed xs x₀ H₀ R) G) seed Δ) (seed ⧺ y) (xs s) =
      preKey H₀ (seed ⧺ y) (xs s) := funext fun i => by
  rw [preKey_apply, preKey_apply, addToRows_coinsInput,
    (sameOffTags_changeTags split seed _ G).stream_eq _ (by decide) (by decide), coinsInput_freeze chain,
    freeze, ite_eq_left (.inr (.inr ⟨i.2, s, rfl⟩))]

theorem alike_freeze (n : Fin S) : Alike seed (xs n) (freeze seed xs (xs n) H₀ R) H₀ := by
  have stream (block) (small : block < 2 ^ 16) (other : block ≠ 1) :
      freeze seed xs (xs n) H₀ R (coinsInput seed (freeze seed xs (xs n) H₀ R) (xs n) block) =
        H₀ (coinsInput seed H₀ (xs n) block) := by
    rw [coinsInput_freeze chain, freeze_stream ⟨block, small, .inl ⟨other, rfl⟩⟩]
  refine ⟨freeze_rows, stream, fun block small => ?_⟩
  rw [tagStart, stream 0 (by decide) (by decide), ← tagStart, freeze_stream ⟨block, small, .inr rfl⟩]

/-- **For a random constant, the hash function of a run is a random function.** -/
theorem ex_freeze (φ : P.Hash → ℝ) :
    ((unif P.Hash).ex fun H₀ => (unif P.Hash).ex fun R => φ (freeze seed xs x₀ H₀ R)) =
      (unif P.Hash).ex φ := by
  -- Let the two functions exchange their frozen bits.
  obtain ⟨mix, hmix⟩ : ∃ mix : P.Hash → P.Hash → P.Hash → P.Hash,
      ∀ H₀ A B q o, mix H₀ A B q o = if IsFrozen seed xs x₀ H₀ q o then A q o else B q o :=
    ⟨_, fun _ _ _ _ _ => rfl⟩
  have chains (H₀ A B) : Agree 6 (mix H₀ A B) B :=
    fun _ use => funext fun o => by rw [hmix, ite_eq_right (not_isFrozen use o)]
  have frozen (H₀ R) :
      freeze seed xs x₀ H₀ R = withSums seed xs (chainSum (mix H₀ R H₀) seed) (mix H₀ H₀ R) := by
    funext q o
    rw [chainSum_congr (chains H₀ R H₀), freeze]
    by_cases step : IsChainStep seed xs q
    · rw [ite_eq_right (not_isFrozen step.1 o), withSums, withSums, ite_eq_left step, ite_eq_left step]
      simp only [stepBefore, (chains H₀ H₀ R).apply (by decide)]
    · rw [withSums, withSums, ite_eq_right step, ite_eq_right step, hmix]
  -- Afterwards one can still tell which bits were frozen, so the exchange can be undone.
  have exchange : Injective fun p : P.Hash × P.Hash => (mix p.1 p.2 p.1, mix p.1 p.1 p.2) := by
    rintro ⟨H, R⟩ ⟨H', R'⟩ h
    obtain ⟨first, second⟩ := Prod.mk.inj h
    dsimp only at first second
    have inputs : coinsInput seed H = coinsInput seed H' := by
      unfold coinsInput
      rw [← chainSum_congr (chains H R H), first, chainSum_congr (chains H' R' H')]
    have kept (H R) : mix H H R (coinsInput seed H x₀ 0) = H (coinsInput seed H x₀ 0) :=
      funext fun o => by rw [hmix, ite_eq_left (.inr (.inl ⟨0, by decide, .inl ⟨by decide, rfl⟩⟩))]
    have start : tagStart seed H x₀ = tagStart seed H' x₀ := by
      rw [tagStart, ← kept H R, second, inputs, kept, tagStart]
    have same (q o) : IsFrozen seed xs x₀ H' q o = IsFrozen seed xs x₀ H q o := by
      rw [IsFrozen, IsFrozen, IsStreamInput, IsStreamInput, start, inputs]
    have both (q o) : H q o = H' q o ∧ R q o = R' q o := by
      have first := congrFun (congrFun first q) o
      have second := congrFun (congrFun second q) o
      rw [hmix, hmix, same] at first second
      split_ifs at first second
      exacts [⟨second, first⟩, ⟨first, second⟩]
    exact Prod.ext (funext fun q => funext fun o => (both q o).1)
      (funext fun q => funext fun o => (both q o).2)
  rw [← ex_withSums (seed := seed) (xs := xs) chain φ,
    ← ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 exchange)), ex_unif_pair]
  simp only [frozen]

end ShannonKEM.KEM.Simulation
