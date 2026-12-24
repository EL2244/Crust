import UnconditionalEncryption.Size.Cells
import UnconditionalEncryption.Size.Execution

/-!
# The circuits for key generation, encryption and decryption

A party computes its cells, copies each of them over its whole block, and runs its step of the protocol on the resulting
table. This table is wrong only in cells that the step does not read.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Fintype Matrix
set_option synthInstance.maxSize 2048

variable {α : Type} {e : α → Tree} {ℓ ν : α → ℕ}

/-- Alice's step depends on one cell in each block of each row. -/
theorem Protocol.alice_congr (P : Protocol) {b b' : P.Table} (α : P.AliceCoins)
    (same : ∀ u j, b (u, j, P.inner.pos (α u) j) = b' (u, j, P.inner.pos (α u) j)) :
    (P.aliceMessage b α, P.aliceSecret b α) = (P.aliceMessage b' α, P.aliceSecret b' α) := by
  have solutions (u) : P.inner.solution (row b u) (α u) = P.inner.solution (row b' u) (α u) := by
    unfold PuzzleSystem.solution row
    simp only [same]
  have hidden : P.hiddenBits b α = P.hiddenBits b' α := funext fun u => congrArg hiddenBit (solutions u)
  unfold aliceSecret aliceMessage
  rw [hidden]
  simp only [solutions]

/-- Bob's step depends on one row in each block of rows. -/
theorem Protocol.bob_congr (P : Protocol) {b b' : P.Table} (y : P.AliceMessage) (γ : P.BobCoins)
    (same : ∀ j, row b (j, P.outer.pos γ j) = row b' (j, P.outer.pos γ j)) :
    (P.bobMessage b y γ, P.bobKey b y γ) = (P.bobMessage b' y γ, P.bobKey b' y γ) := by
  have solution : P.bobSolution b y γ = P.bobSolution b' y γ := by
    unfold bobSolution PuzzleSystem.solution
    simp only [same]
  have message : P.bobMessage b y γ = P.bobMessage b' y γ :=
    Prod.ext (congrArg identifier solution) (if_congr (exists_congr fun j => by rw [same]) rfl rfl)
  rw [bobKey, bobKey, message, solution]

/-- Up to a constant factor, the length of the public key, and so the work of each party. -/
def Design.work {ℓ : ℕ} (D : Design ℓ) (ν : ℕ) : ℕ := (D.lengths + 1) * (D.k * (D.protocol.N * ν))

/-- The design is computed in polynomial time, its pad has a linear number of gates, and the look-ups of a table have more
bits than an execution of the protocol has gates. -/
structure Design.Computed (e : α → Tree) (D : ∀ a, Design (ℓ a)) (ν : α → ℕ) : Prop where
  ℓ_ptime : PTime e ℓ
  k : PTime e fun a => (D a).k
  lengths : PTime e fun a => (D a).lengths
  protocol : Protocol.Computed e fun a => (D a).protocol
  layout : Layout.Computed (ext e fun a => Fin (D a).lengths) (fun p => (D p.1).layout p.2)
    (fun p => (D p.1).protocol.H) (fun p => (D p.1).protocol.N) fun p => ν p.1
  pad : Cheap e (fun a (κ : Str (D a).k) => (D a).G *ᵥ κ) ℓ
  ℓ_le : ∀ a, ℓ a ≤ (D a).k
  le_ν : ∀ a, (D a).protocol.N ^ 3 ≤ ν a

namespace Design.Computed
variable {D : ∀ a, Design (ℓ a)} (h : Computed e D ν)
variable {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))]

theorem le_work {ℓ : ℕ} (D : Design ℓ) (ν : ℕ) : D.k * (D.protocol.N * ν) ≤ D.work ν :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

include h

theorem ν_pos (a : α) : 0 < ν a := (Nat.pow_pos (h.protocol.outer.N_pos a)).trans_le (h.le_ν a)

theorem execution_le (a : α) : (D a).protocol.N ^ 4 ≤ (D a).protocol.N * ν a :=
  (pow_succ' _ 3).trans_le (Nat.mul_le_mul_left _ (h.le_ν a))

theorem ℓ_le_work (a : α) : ℓ a ≤ (D a).work (ν a) :=
  (h.ℓ_le a).trans <| (Nat.le_mul_of_pos_right _ (Nat.mul_pos (h.protocol.outer.N_pos a) (h.ν_pos a))).trans (le_work _ _)

/-- One step of the protocol, in all executions. -/
theorem eachExecution {f : ∀ a, X a → Y a} (hf : Cheap e f fun a => (D a).protocol.N ^ 4) :
    Cheap e (fun a (x : Fin (D a).k → X a) i => f a (x i)) fun a => (D a).work (ν a) :=
  (hf.mono h.execution_le).each (.fin h.k) fun a => by simpa using le_work (D a) (ν a)

/-- Adding the pad to a string. -/
theorem addPad : Cheap e (fun a (x : Str (D a).k × Str (ℓ a)) => (D a).G *ᵥ x.1 + x.2) fun a => (D a).work (ν a) :=
  (((cheap_bitwise (.fin h.ℓ_ptime) (· + ·)).mono (t := ℓ) (by simp)).comp
    ((h.pad.on fun a (x : Str (D a).k × Str (ℓ a)) => x.1).pair (.wires fun a x => x.2))).mono h.ℓ_le_work

/-- A party computes one cell of each block, in all tables. -/
theorem cells {Block : α → Type} [∀ a, Coded (Block a)] [∀ a, Fintype (Block a)]
    {cell : ∀ a, Block a → Fin (D a).protocol.H → (D a).protocol.Cell} {choice : ∀ a, X a → Block a → Fin (D a).protocol.H}
    (marked : OnePerBlock e cell choice (fun a => (D a).protocol.N) ν) :
    Cheap e (fun a (x : (D a).Description × ((D a).Cells → F2) × (Fin (D a).k → X a)) i β =>
      (D a).table x.1 x.2.1 i (cell a β (choice a (x.2.2 i) β))) fun a => (D a).work (ν a) := by
  have oneLength := (h.layout.cells h.k.weaken (marked.pull Sigma.fst ptree_ext)).on
    fun p (x : (D p.1).Description × ((D p.1).Cells → F2) × (Fin (D p.1).k → X p.1)) => (x.1 p.2, x.2.2)
  have allLengths := (Cheap.pi (s := fun a => (D a).k * ((D a).protocol.N * ν a)) (.fin h.lengths)
    (f := fun a (x : (D a).Description × ((D a).Cells → F2) × (Fin (D a).k → X a)) j i β =>
      ((D a).layout j).cell (x.1 j) (i, cell a β (choice a (x.2.2 i) β))) oneLength).mono
    (t := fun a => (D a).work (ν a)) fun a => Nat.mul_le_mul_right _ (by simp)
  have offsets := ((marked.cheap (fun _ => F2) (.const _) 1 fun a => by simpa using Nat.succ_le_of_lt (h.ν_pos a)).each
    (t := fun a => (D a).work (ν a)) (.fin h.k) fun a => by simpa using le_work (D a) (ν a)).on
      fun a (x : (D a).Description × ((D a).Cells → F2) × (Fin (D a).k → X a)) i => (fun c => x.2.1 (i, c), x.2.2 i)
  have total : Cheap e (fun a (x : F2 × Str (D a).lengths) => x.1 + ∑ j, x.2 j) fun a => (D a).lengths + 1 :=
    have sum := ((cheap_sum (.fin h.lengths)).mono (t := fun a => (D a).lengths + 1) (by simp)).on
      fun a (x : F2 × Str (D a).lengths) => x.2
    (Cheap.gate (· + ·) (.wires _ UProj.id.fst) sum fun _ => Nat.succ_pos _ :)
  have totals := (total.each marked.blocks fun _ => le_rfl).each (t := fun a => (D a).work (ν a)) (.fin h.k) fun a => by
    have blocks_le : card (Block a) ≤ (D a).protocol.N * ν a :=
      (Nat.le_of_dvd (h.protocol.outer.N_pos a) (Dvd.intro _ (marked.card_eq a))).trans
        (Nat.le_mul_of_pos_right _ (h.ν_pos a))
    rw [Fintype.card_fin, ← mul_assoc, mul_comm, work]
    gcongr
  exact (totals.on fun a (x : (Fin (D a).k → Block a → F2) × (Fin (D a).lengths → Fin (D a).k → Block a → F2)) i β =>
    (x.1 i β, fun j => x.2 j i β)).comp (offsets.pair allLengths)

/-- Alice reads one cell in each block of each row. -/
theorem aliceReads : OnePerBlock e (fun a (β : (D a).protocol.Row × Fin (D a).protocol.inner.blocks) i => (β.1, β.2, i))
    (fun a (c : (D a).protocol.AliceCoins) β => (D a).protocol.inner.pos (c β.1) β.2) (fun a => (D a).protocol.N) ν := by
  have blocks := h.protocol.rows.prod (.fin h.protocol.inner.blocks)
  have H := h.protocol.outer.H_ptime
  refine ⟨blocks, H, by ptime, fun a => by simp [Protocol.N, mul_assoc], ?_⟩
  exact (Cheap.wires fun a (x : (D a).protocol.Row → Fin (D a).protocol.inner.blocks → Str (D a).protocol.H)
    (β : (D a).protocol.Row × Fin (D a).protocol.inner.blocks) => x β.1 β.2).comp
      ((h.protocol.eachRow h.protocol.inner.places).mono h.execution_le)

/-- Bob reads one row in each block of rows. -/
theorem bobReads : OnePerBlock e (fun a (β : Fin (D a).protocol.outer.blocks × (D a).protocol.inner.Place) i => ((β.1, i), β.2))
    (fun a (γ : (D a).protocol.BobCoins) β => (D a).protocol.outer.pos γ β.1) (fun a => (D a).protocol.N) ν := by
  have H := h.protocol.outer.H_ptime
  have blocks := (Listed.fin h.protocol.outer.blocks).prod ((Listed.fin h.protocol.inner.blocks).prod (.fin H))
  refine ⟨blocks, H, by ptime, fun a => by simp only [Protocol.N, card_prod, Fintype.card_fin]; ring, ?_⟩
  exact (Cheap.wires fun a (x : Fin (D a).protocol.outer.blocks → Str (D a).protocol.H)
    (β : Fin (D a).protocol.outer.blocks × (D a).protocol.inner.Place) => x β.1).comp
      ((h.protocol.once h.protocol.outer.places).mono h.execution_le)

/-- Alice's first step, on all tables. -/
theorem aliceSteps : Cheap e (fun a (x : (D a).GenCoins) i => ((D a).protocol.aliceMessage ((D a).table x.1 x.2.1 i) (x.2.2 i),
    (D a).protocol.aliceSecret ((D a).table x.1 x.2.1 i) (x.2.2 i))) fun a => (D a).work (ν a) := by
  have steps := ((h.eachExecution h.protocol.alice).on
    fun a (x : (Fin (D a).k → (D a).protocol.Row × Fin (D a).protocol.inner.blocks → F2) ×
      (Fin (D a).k → (D a).protocol.AliceCoins)) i => (fun c => x.1 i (c.1, c.2.1), x.2 i)).comp
    ((h.cells h.aliceReads).pair (.wires fun a x => x.2.2))
  refine steps.congr fun a x => funext fun i => ?_
  dsimp only
  apply Protocol.alice_congr
  exact fun _ _ => rfl

theorem keyGeneration : Cheap e (fun a x => ((D a).publicKey x, (D a).secretKey x)) fun a => (D a).work (ν a) := by
  have keys := (Cheap.wires (e := e)
    fun a (x : (D a).GenCoins × (Fin (D a).k → (D a).protocol.AliceMessage × (D a).protocol.AliceSecret)) =>
      ((x.1.1, x.1.2.1, fun i => (x.2 i).1), fun i => (x.2 i).2)).comp ((Cheap.wires _ UProj.id).pair h.aliceSteps)
  exact keys.congr fun a ⟨x, o, α⟩ => by dsimp only [publicKey, secretKey]

/-- Bob's step, on all tables. -/
theorem bobSteps : Cheap e (fun a (x : (D a).PublicKey × Str (ℓ a) × (D a).EncCoins) i =>
    ((D a).protocol.bobMessage ((D a).table x.1.1 x.1.2.1 i) (x.1.2.2 i) (x.2.2 i),
      (D a).protocol.bobKey ((D a).table x.1.1 x.1.2.1 i) (x.1.2.2 i) (x.2.2 i))) fun a => (D a).work (ν a) := by
  have read := (h.cells h.bobReads).on fun a (x : (D a).PublicKey × Str (ℓ a) × (D a).EncCoins) => (x.1.1, x.1.2.1, x.2.2)
  have steps := ((h.eachExecution h.protocol.bob).on
    fun a (x : (Fin (D a).k → Fin (D a).protocol.outer.blocks × (D a).protocol.inner.Place → F2) ×
      (Fin (D a).k → (D a).protocol.AliceMessage) × (D a).EncCoins) i => (fun c => x.1 i (c.1.1, c.2), x.2.1 i, x.2.2 i)).comp
    (read.pair (.wires fun a x => (x.1.2.2, x.2.2)))
  refine steps.congr fun a x => funext fun i => ?_
  dsimp only
  apply Protocol.bob_congr
  exact fun _ => funext fun _ => by dsimp only [Protocol.row]

theorem encryption : Cheap e (fun a (x : (D a).PublicKey × Str (ℓ a) × (D a).EncCoins) => (D a).encrypt x.1 x.2.1 x.2.2)
    fun a => (D a).work (ν a) := by
  have send := (Cheap.wires fun a (x : (Fin (D a).k → (D a).protocol.BobMessage × F2) × Str (ℓ a)) i => (x.1 i).1).pair
    (h.addPad.on fun a (x : (Fin (D a).k → (D a).protocol.BobMessage × F2) × Str (ℓ a)) => (fun i => (x.1 i).2, x.2))
  have whole := send.comp (h.bobSteps.pair (.wires fun a x => x.2.1))
  exact whole.congr fun a ⟨⟨x, o, y⟩, m, γ⟩ => by dsimp only [encrypt]

theorem decryption :
    Cheap e (fun a (x : (D a).SecretKey × (D a).Ciphertext) => (D a).decrypt x.1 x.2) fun a => (D a).work (ν a) :=
  h.addPad.comp <| ((h.eachExecution h.protocol.aliceKey).on
    fun a (x : (D a).SecretKey × (D a).Ciphertext) i => (x.1 i, x.2.1 i)).pair
      (.wires fun a (x : (D a).SecretKey × (D a).Ciphertext) => x.2.2)

end Design.Computed
end UnconditionalEncryption
