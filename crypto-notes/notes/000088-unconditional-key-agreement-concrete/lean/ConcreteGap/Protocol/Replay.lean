import ConcreteGap.Protocol.Excluded
import ConcreteGap.Chain.Defs

/-!
# The key is the end of a chain of look-ups

Anyone who has the transcript can replay the protocol: remove the masks of a stage, look up the symbols that the parties
found, and hash them to the next seed. For fixed messages this is a `SeedChain`, and its last seed is the parties' key.
-/

noncomputable section
namespace ConcreteGap.Parameters
open Complexity Finset Classical Layout

variable (p : Parameters)

/-- What was said in stage `j`, if the messages are `m` and the sampler seed was `π`. -/
def heard (m : p.Messages) (j : ℕ) (π : Fin (p.samplerLength j) → F2) (β : ℕ) : Talk :=
  p.said (fun v i => m v i + p.masks j π v.1.2 i) j β

/-- The chain of seeds, for the messages `m`. Its state is the conversation so far. -/
abbrev chain (m : p.Messages) : SeedChain p.Bit p.samplerLength p.hashLength where
  State := Conversation
  start := 0
  advance j c π := Function.update c j (p.heard m j π)
  sampled j π := {i | j < p.K ∧ ∃ β < p.buckets j, p.Reaches j (p.heard m j π β) (p.depth j) ∧
    p.column j β (p.heard m j π β) = i.1.1 ∧ p.tile (p.heard m j π β) = i.1.2}
  excluded j c := {i | p.Excluded c j i.1.1 i.1.2}
  digest j c π h t := p.digest j h (p.array c j (p.heard m j π) t)

/-- The key, as a function of the transcript. -/
def keyOf (τ : p.Transcript) : Fin 128 → F2 := fun i => pad ((p.chain τ.2.2).seed p.K τ.1 τ.2.1).1 i

/-- The messages `m` without their masks. -/
def unmasked (σ : p.Seed 0) (t : p.Bit → F2) (m : p.Messages) : p.Messages :=
  fun v i => m v i + p.masks v.1.1 ((p.chain m).seed v.1.1 σ t).1 v.1.2 i

variable {p} {m : p.Messages} {σ : p.Seed 0} {t t' : p.Bit → F2} {j k : ℕ}

theorem said_unmasked : p.said (p.unmasked σ t m) j = p.heard m j ((p.chain m).seed j σ t).1 := by
  unfold heard said continued unmasked
  dsimp only

/-- The state of the chain is the conversation so far. -/
theorem state_eq (hk : k < j) : (p.chain m).state j σ t k = p.said (p.unmasked σ t m) k := by
  rw [said_unmasked]
  induction hk with
  | refl => exact Function.update_self ..
  | step lt ih => exact (Function.update_of_ne (Nat.ne_of_lt lt) ..).trans ih

/-- The chain has the seeds that the parties would compute after the unmasked conversation. -/
theorem seed_unmasked (j : ℕ) : p.seed σ t (p.said (p.unmasked σ t m)) j = (p.chain m).seed j σ t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [seed, ih, SeedChain.seed, SeedChain.run, SeedChain.next, array, said_unmasked (j := j),
      ← successful_congr (c := (p.chain m).state j σ t) fun k hk => state_eq hk]

theorem masked_unmasked (σ : p.Seed 0) (t : p.Bit → F2) :
    Function.LeftInverse (fun m => p.masked σ t (p.said m)) (p.unmasked σ t) := fun m => funext₂ fun v i => by
  simp only [masked, seed_unmasked, said_val, pad_val, unmasked, CharTwo.add_cancel_right]

/-- Removing the masks is a bijection. -/
theorem unmasked_bijective (σ : p.Seed 0) (t : p.Bit → F2) : (p.unmasked σ t).Bijective :=
  (masked_unmasked σ t).injective.bijective_of_finite

/-- So is adding them. -/
theorem masked_bijective (σ : p.Seed 0) (t : p.Bit → F2) : Function.Bijective fun m => p.masked σ t (p.said m) :=
  (masked_unmasked σ t).surjective.bijective_of_finite

/-- **The replay ends with the parties' key.** -/
theorem keyOf_masked (m : p.Messages) : p.keyOf (σ, t, p.masked σ t (p.said m)) = p.key σ t (p.said m) := by
  obtain ⟨m, rfl⟩ := (unmasked_bijective σ t).2 m
  unfold keyOf key
  rw [seed_unmasked, show p.masked σ t _ = m from masked_unmasked σ t m]

/-- The array depends only on the rows that are reached. -/
theorem array_congr {c : Conversation} {v : ℕ → Talk}
    (same : ∀ β < p.buckets j, p.Reaches j (v β) (p.depth j) → ∀ i : p.Bit,
      p.column j β (v β) = i.1.1 → p.tile (v β) = i.1.2 → t' i = t i) : p.array c j v t' = p.array c j v t := by
  unfold array compact
  refine funext fun i => sum_congr rfl fun β hβ => ?_
  split_ifs with success
  · refine congrFun (dite_congr rfl (fun h => ?_) fun _ => rfl) _
    rw [funext fun i => same β (mem_range.1 hβ) success.1.2.1 ((⟨_, h⟩, p.tile (v β)), i) rfl rfl]
  · rfl

/-- A stage reads only the rows that it samples, and these are excluded from then on. -/
theorem hasStages (m : p.Messages) : (p.chain m).HasStages p.K where
  reads_sampled j hj c π h t t' same := congrArg (p.digest j h) <| array_congr fun β hβ reaches i column tile =>
    same i (mem_filter.2 ⟨mem_univ _, hj, β, hβ, reaches, column, tile⟩)
  excluded_settle j _ σ t t' same := by
    suffices ∀ k ≤ j, (p.chain m).run σ t' k = (p.chain m).run σ t k from this j le_rfl
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [SeedChain.run, SeedChain.run, ih (by omega)]
      have array (c) := array_congr (t := t) (t' := t') (c := c) (j := k) (v := (p.chain m).state j σ t k)
        fun β _ reaches i column tile => same i (mem_filter.2 ⟨mem_univ _, column ▸ tile ▸ excluded_of_used hk reaches⟩)
      simp only [state_eq hk, said_unmasked] at array
      simp only [SeedChain.next, array]
  sampled_last π := by simp
  seed_last := by simp [hashLength, samplerLength]

end ConcreteGap.Parameters
