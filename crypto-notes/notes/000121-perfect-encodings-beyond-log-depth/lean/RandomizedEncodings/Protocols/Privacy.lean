import RandomizedEncodings.Protocols.Cubic

/-! # The three-round protocol is private

We match the real coins with the simulator's, one use after another, so that the minority sees the same in both. -/

noncomputable section

namespace RandomizedEncodings.Protocols.Cubic

open Complexity Finset

variable {K : Type} [Field K] [Algebra F2 K] {ℓ k parties : ℕ} {E : RandomizedEncoding ℓ k} (S : Cubic K E parties)
  (owner : Fin ℓ → Fin parties) {T : Finset (Fin parties)}

/-- The terms of an execution, with those of one party changed so that they add up to `w`. -/
def forgedTerms (honest : Fin parties) (z : Str ℓ) (r : S.Coins) (w : Str E.length) (p : Fin parties)
    (j : Fin E.length) : K :=
  S.terms owner z r p j + if p = honest then cubePoint w j - ∑ q, S.terms owner z r q j else 0

/-- The simulated messages, from the minority's inputs `z` and the output `y`. -/
def simulated (honest : Fin parties) (z : Str ℓ) (y : Str k) (r : S.Coins) :
    Fin parties → Fin 3 → Fin parties → Slot E → K :=
  S.messages owner z r (S.forgedTerms owner honest z r (E.simulator (Sum.elim y (S.jointCoins r.1))))

/-- One party outside `T` can bring about any change in the coins of the encoding. -/
theorem jointCoins_hides [Finite K] {honest : Fin parties} (hT : honest ∉ T) {P : Str E.coins → Str E.coins → Prop}
    (h : Matched P) : Matched fun r r' => (∀ p ∈ T, r p = r' p) ∧ P (S.jointCoins r) (S.jointCoins r') := by
  obtain ⟨σ, h⟩ := h
  let change (x : Str E.coins) (p : Fin parties) (c : Fin E.coins) : K :=
    algebraMap F2 K (if p = honest then F2.ofBool (σ x c) - F2.ofBool (x c) else 0)
  have changed (r) : S.jointCoins (r + change (S.jointCoins r)) = σ (S.jointCoins r) := by
    funext c
    have : F2.ofBool (S.jointCoins r c) = ∑ p, S.χ (r p c) := F2.ofBool_toBool _
    rw [jointCoins]
    simp only [Pi.add_apply, map_add, change, S.χ_bit, sum_add_distrib, this]
    simp
  have injective : Function.Injective fun r => r + change (S.jointCoins r) := fun r r' e => by
    have same : S.jointCoins r = S.jointCoins r' := σ.injective (by rw [← changed, ← changed]; exact congrArg _ e)
    simpa [same] using e
  refine ⟨.ofBijective _ (Finite.injective_iff_bijective.1 injective), fun r => ⟨fun p hp => funext fun c => ?_, ?_⟩⟩
  · show _ = r p c + change (S.jointCoins r) p c
    simp [change, ne_of_mem_of_not_mem hp hT]
  · show P _ (S.jointCoins (r + change (S.jointCoins r)))
    exact (changed r).symm ▸ h _

theorem inputsOf_inputsOf {p : Fin parties} (hp : p ∈ T) (z : Str ℓ) :
    inputsOf owner {p} (inputsOf owner T z) = inputsOf owner {p} z := by
  funext i
  by_cases h : owner i = p <;> simp [inputsOf, h, hp]

/-- The coins and the messages of a minority are distributed as in the simulation. -/
theorem hides [Finite K] {f : Str ℓ → Str k} (perfect : E.IsPerfect f) (minority : 2 * #T < parties)
    {honest : Fin parties} (hT : honest ∉ T) (z : Str ℓ) :
    Matched fun r r' : Fin parties → S.Tape → K => ∀ q ∈ T, r q = r' q ∧
      S.protocol.got owner z r 3 q = S.simulated owner honest (inputsOf owner T z) (f z) (S.sorted r') q := by
  refine .of_equiv S.sorted.symm ?_
  simp only [got_eq, Equiv.apply_symm_apply]
  have own := fun p (hp : p ∈ T) => inputsOf_inputsOf owner hp z
  generalize inputsOf owner T z = z' at own ⊢
  -- The coins of the encoding: the real encoding equals the simulated one.
  refine .prod ((S.jointCoins_hides hT (.of_law_eq (perfect.hides z))).mono ?_)
  rintro r₀ r₀' ⟨coins₀, encoding⟩
  -- The first round of shares.
  have parts : ∀ p ∈ T, S.parts owner z r₀ p = S.parts owner z' r₀' p := fun p hp => by
    rw [parts, parts, own p hp, coins₀ p hp]
  refine .prod ((S.sharing.hides minority parts).mono ?_)
  rintro r₁ r₁' ⟨coins₁, shares₁⟩
  have held₁ : ∀ q ∈ T, S.sharing.held (S.parts owner z r₀) r₁ q = S.sharing.held (S.parts owner z' r₀') r₁' q :=
    fun q hq => funext fun v => sum_congr rfl fun p _ => shares₁ q hq p v
  -- The second round of shares.
  have products : ∀ p ∈ T, S.products owner z r₀ r₁ p = S.products owner z' r₀' r₁' p := fun p hp =>
    congrArg (S.product p) (held₁ p hp)
  refine .prod ((S.sharing.hides minority products).mono ?_)
  rintro r₂ r₂' ⟨coins₂, shares₂⟩
  -- The pads: the minority's terms are the same, and so is the sum of all terms.
  let w := E.simulator (Sum.elim (f z) (S.jointCoins r₀'))
  have terms : ∀ p ∈ T, S.terms owner z (r₀, r₁, r₂, 0) p = S.forgedTerms owner honest z' (r₀', r₁', r₂', 0) w p := by
    intro p hp
    funext j
    rw [forgedTerms, ite_eq_right (ne_of_mem_of_not_mem hp hT), add_zero]
    exact congrArg₂ (S.term p · · j) (held₁ p hp) (funext fun v => sum_congr rfl fun p' _ => shares₂ p hp p' v)
  refine (padded_hides hT terms fun j => ?_).mono ?_
  · rw [sum_terms, show E.encode z (S.jointCoins r₀) = w from encoding]
    simp [forgedTerms, sum_add_distrib]
  rintro pad pad' ⟨pads, announced⟩ q hq
  constructor
  · funext i
    rcases i with c | ⟨v, i⟩ | ⟨v, i⟩ | ⟨p, j⟩
    exacts [congrFun (coins₀ q hq) c, congrFun₂ (coins₁ q hq) v i, congrFun₂ (coins₂ q hq) v i,
      congrFun (pads q p (.inl hq)) j]
  · funext round p slot
    match round, slot with
    | 0, .inl v => exact shares₁ q hq p v
    | 0, .inr (.inr j) => exact congrFun (pads p q (.inr hq)) j
    | 1, .inr (.inl v) => exact shares₂ q hq p v
    | 2, .inr (.inr j) => exact congrFun₂ announced p j
    | 0, .inr (.inl _) | 1, .inl _ | 1, .inr (.inr _) | 2, .inl _ | 2, .inr (.inl _) => rfl

end RandomizedEncodings.Protocols.Cubic
