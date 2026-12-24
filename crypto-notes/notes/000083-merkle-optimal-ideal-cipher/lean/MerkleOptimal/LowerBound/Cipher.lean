import Shared.Probability.Basic
import MerkleOptimal.Background.Relabeling

/-!
# A secure protocol moves from a random oracle to an ideal cipher

This is the last paragraph of Section 10. Use the points as keys and the answers as blocks. For a fixed block `z`, the
function `H κ = π κ z` is a random oracle, and the parties run their protocol with it. An eavesdropper who has only `H`
can simulate the whole cipher, with coins of her own and one query to `H` for each query to the cipher.
-/

noncomputable section
namespace MerkleOptimal
open Cryptography Equiv

variable {X Y : Type} [DecidableEq Y] (z : Y)

/-- Change the cipher `σ`, by one swap for each key, so that it maps `z` to `H κ`. -/
def adjust (σ : X → Perm Y) (H : X → Y) (κ : X) : Perm Y := swap (σ κ z) (H κ) * σ κ

variable [Finite X] [Finite Y] [Nonempty Y]

/-- If `σ` and `H` are uniform, then so is the result, because adjusting back is the same operation. -/
theorem law_adjust : (law fun p : (X → Perm Y) × (X → Y) => adjust z p.1 p.2) = unif (X → Perm Y) :=
  law_fst_of_bijective (e := fun p : (X → Perm Y) × (X → Y) => (adjust z p.1 p.2, (p.1 · z))) <|
    Function.Involutive.bijective fun p => by ext <;> simp [adjust, swap_comm (p.2 _)]

variable {QA QB : ℕ} {γ n : ℝ}

section
omit [DecidableEq Y]
variable {Q R Ξ : Type} [Finite Ξ] [Nonempty Ξ] {world : Law (Q → R)} {hash : Translation X Y Q R}
  {simulator : Ξ → Translation Q R X Y} (back : ∀ σ H, hash.oracle ((simulator σ).oracle H) = H)
  (simulated : world = (unif _).bind fun σ => (randomOracle X Y).map (simulator σ).oracle)
include back simulated

/-- Let the oracle `world` contain a random oracle, and let it be simulated from that with coins `σ`. An eavesdropper
who uses `world` does no better than one who has only the random oracle. -/
theorem Broken.of_simulation {A B M K : Type} {P : OracleProtocol X Y A B M K}
    (h : Broken (hash.protocol P) world γ n) : Broken P (randomOracle X Y) γ n := by
  obtain ⟨eve, few, wins⟩ := h
  have random σ : ((randomOracle X Y).map (simulator σ).oracle).map hash.oracle = randomOracle X Y := by
    simp only [Law.map_map, back, Law.map_id]
  -- Fix the best coins of the simulator.
  rw [simulated, loss_bind] at wins
  obtain ⟨σ, best⟩ := Law.exists_le_ex (unif Ξ) fun σ =>
    loss (hash.protocol P) ((randomOracle X Y).map (simulator σ).oracle) fun t O => (eve t).run O
  refine ⟨fun t => (simulator σ).alg (eve t), fun t => Translation.atMost_alg _ (few t), ?_⟩
  refine le_of_eq_of_le ?_ (best.trans wins)
  conv_lhs => rw [← random σ, ← hash.loss_protocol]
  refine loss_congr _ fun O possible t => ?_
  obtain ⟨H, -, rfl⟩ := Law.mem_support_map.1 possible
  rw [back, Translation.run_alg]

/-- So a lower bound for the random oracle carries over. -/
theorem SomeUnbroken.of_simulation (h : SomeUnbroken (randomOracle X Y) QA QB γ n) : SomeUnbroken world QA QB γ n := by
  obtain ⟨A, B, M, P, budget, messages, error, safe⟩ := h
  have contains : world.map hash.oracle = randomOracle X Y := by
    simp only [simulated, Law.bind_map, Law.map_map, back, Law.map_id, Law.bind_const]
  exact ⟨A, B, M, hash.protocol P, hash.budget_protocol P (contains ▸ budget), messages,
    by rwa [hash.error_protocol, contains], fun broken => safe (broken.of_simulation back simulated)⟩

end

omit [DecidableEq Y] in
/-- A lower bound for a random oracle is a lower bound for an ideal cipher. -/
theorem SomeUnbroken.idealCipher (h : SomeUnbroken (randomOracle X Y) QA QB γ n) :
    SomeUnbroken (idealCipher X Y) QA QB γ n := by
  classical
  obtain ⟨z⟩ := id ‹Nonempty Y›
  exact h.of_simulation (hash := ⟨fun κ => (κ, true, z), fun _ y => y⟩)
    (simulator := fun σ => ⟨fun q => q.1, fun q y => bothWays (adjust z σ (fun _ => y) q.1) q.2⟩)
    (fun σ H => funext fun κ => swap_apply_left _ _) ((law_comp (law_adjust z) _).symm.trans (law_prod _))

omit [DecidableEq Y] in
/-- The same for permutations with forward queries only. -/
theorem SomeUnbroken.forwardOnly (h : SomeUnbroken (randomOracle X Y) QA QB γ n) :
    SomeUnbroken (forwardOnly fun _ : X => Y) QA QB γ n := by
  classical
  obtain ⟨z⟩ := id ‹Nonempty Y›
  exact h.of_simulation (hash := ⟨fun κ => ⟨κ, z⟩, fun _ y => y.2⟩)
    (simulator := fun σ => ⟨fun q => q.1, fun q y => ⟨q.1, adjust z σ (fun _ => y) q.1 q.2⟩⟩)
    (fun σ H => funext fun κ => swap_apply_left _ _) ((law_comp (law_adjust z) _).symm.trans (law_prod _))

end MerkleOptimal
