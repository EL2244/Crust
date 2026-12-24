import Vrf.Transparency.Main.Fresh
/-! # One generation: the games can be won and lost -/
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early
variable {X Z Key S F B : Type} {V : Z → Type} [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S]

section Alternating
variable [Field F] [Fintype F] (π : Equiv.Perm F) (ν : (z : Z) → PMF (V z)) (j : ℕ)
/-- Tests the public key against the permutation `π`. -/
def testKey : Teller (Alternating.KeyHash S F) X F F (Alternating.Pub S F) V Prop :=
  (fun p : Alternating.Pub S F => p.c = π p.h) <$> call Tell.pub
/-- A cipher that ignores its key loses one generation, and so the weak PRF game, with no call but the first pair. -/
theorem keyless_loses :
    (Alternating.labelling (S := S) fun _ : Key => π).fresh (Alternating.world (X := X) ν) j (testKey π) = 1 - 1 / Fintype.card F ∧
    weakPrf (Alternating.world (S := S) (X := X) ν) (fun _ : Key => π) (Alternating.reduction j (testKey π)) =
      1 - 1 / Fintype.card F := by
  refine (fun h => ⟨h, ((fresh_alternating X Z Key S F V (fun _ => π) ν).2 j _).1 ▸ h⟩) ?_
  rw [Labelling.fresh_hosts]
  simp [Alternating.world, Random.pr_world, testKey, Labelling.realHost, Labelling.idealHost, Labelling.key,
    Labelling.keyless, Alternating.labelling, out, mean_lawWith_seq, mean_lawWith_map, lawWith_sample, mean_ind_eq]
end Alternating

section Block
variable [AddCommGroup B] [Fintype B] (E : Key → Equiv.Perm B) (p : Block.Padding X B) (H : Env S fun _ => B)
  (ν : (z : Z) → PMF (V z)) (j : ℕ)
/-- With a uniform permutation as the cipher, one generation is perfect. -/
theorem ideal_cipher (D) : (Block.labelling (S := S) (id : Equiv.Perm B → _) p).fresh (Block.world H p ν) j D = 0 :=
  ((fresh_block X Z _ S B V id p H ν).2 j D).1.trans (sub_self _)
/-- Compares a label with the first block of the public key. -/
def testLabel (x : X) : Teller (fun _ : S => B) X B B (Block.Pub S B) V Prop := do
  let a : Block.Pub S B ← call Tell.pub; let y : B ← call (Tell.label x); pure (y = a.c₀)
/-- A padding that hits a reserved block loses, whatever the cipher. -/
theorem reserved_loses (x : X) :
    (Block.labelling E p).fresh (world H (fun _ => .pure p.r₀) ν) j (testLabel x) = 1 := by
  have : Nonempty B := ⟨0⟩
  have free : ∀ c₀ c₁ : B, ∃ y, y ≠ c₀ ∧ y ≠ c₁ := fun c₀ c₁ => by
    by_contra! h
    have := h p.r₀; have := h p.r₁; have := h (p.pad x); have := p.ne; have := p.free x
    grind
  have zero : ∀ c₀ c₁ : B, mean (given (unif B) fun y => y ≠ c₀ ∧ y ≠ c₁) (fun y => ind (y = c₀)) = 0 := fun c₀ c₁ =>
    (mean_ind_eq_zero ..).2 fun y hy => ((mem_given_unif (free c₀ c₁)).1 hy).1
  rw [Labelling.fresh_hosts]
  simp [pr_eq_out, world, rom, beside, Env.random, testLabel, Labelling.realHost, Labelling.idealHost, Labelling.key,
    Labelling.keyless, Labelling.draw, Block.labelling, out, mean_lawWith_seq, mean_lawWith_map, lawWith_sample, lawWith_call,
    blockLabel, zero]
end Block

/-- Blocks of 128 bits, inputs of 96 bits padded with zeros, and two reserved blocks that end otherwise. -/
def padding : Block.Padding (Fin 96 → ZMod 2) ((Fin 96 → ZMod 2) × (Fin 32 → ZMod 2)) :=
  ⟨(·, 0), (0, 1), (1, 1), fun _ _ h => congrArg Prod.fst h, by simp, by simp⟩
theorem page_padding : Fintype.card ((Fin 96 → ZMod 2) × (Fin 32 → ZMod 2)) = 2 ^ 128 ∧ ∀ x, padding.pad x = (x, 0) :=
  ⟨by simp, fun _ => rfl⟩
instance [Field F] : Nonempty (Alternating.Pub S F) := ⟨⟨true, Classical.ofNonempty, 0, 0, 1, 0⟩⟩
instance [Zero B] : Nonempty (Block.Pub S B) := ⟨⟨Classical.ofNonempty, 0, 0, 0⟩⟩
end Vrf.Transparency.Witness
