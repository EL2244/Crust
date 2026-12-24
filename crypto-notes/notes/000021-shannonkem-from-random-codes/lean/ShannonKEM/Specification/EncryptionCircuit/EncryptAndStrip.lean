import ShannonKEM.GeneralForm.Failures
import ShannonKEM.Specification.EncryptionCircuit.SparseProduct
import ShannonKEM.Background.Circuits.CircuitsOnWires
import ShannonKEM.Specification.DecoderCircuit.Interface
/-! This file bounds the cost of encryption and of computing the input of the message decoder. The
theorem `stripped` bounds the cost of computing the decoding table, applying `strip` to each
component of a ciphertext, and running a given circuit on the results. The theorem `sealsAny` shows
that, given a circuit of cost at most `e` for the message code and under numerical conditions on the
parameters and on `a` and `b`, encryption costs at most `a + e + b * h`, where `h` is the cost of a
hash query. -/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Gates
open Classical Sum Transform Counting Scheme
variable [Coding] {R : Parameters}
/-- The arguments of decryption: the secret key, the blocks of the matrix and the masks, the
ciphertext, and which messages fit the tag. -/
abbrev Job (R : Parameters) : Type := R.encryption.Sk × (Fin R.encryption.matrixBlocks ⊕ Fin R.encryption.maskBlocks → Block) × (R.encryption.withLongTag.Ct → Bit) × ((Fin R.lm → Bit) → Prop)
/-- The input bits of the circuit: the halves `v` of the secret vectors, the blocks and the
ciphertext. -/
def given (R : Parameters) (x : Job R) : Fin R.la × Fin R.k2 ⊕ (Fin R.encryption.matrixBlocks ⊕ Fin R.encryption.maskBlocks) × Fin 1088 ⊕ R.encryption.withLongTag.Ct → Bit :=
  Sum.elim (fun (i, r) => R.keyVectors x.1 i (inr r)) (Sum.elim (fun (j, b) => x.2.1 j b) x.2.2.1)
/-- The input bits of the message decoder: the masks, the decoding table and the received bits. -/
def fed (R : Parameters) (x : Job R) : Fin R.maskBlocks × Fin 1088 ⊕ (Fin R.slots ⊕ Fin R.lb) × Fin R.la → Bit :=
  Sum.elim (fun p => x.2.1 (inr p.1) p.2) fun p => Sum.elim (R.decodingTable x.1 (x.2.1 ∘ inl)) (R.strip x.1 ((x.2.2.1 ∘ inr) ∘ inl)) p.1 p.2
/-- This bounds the cost of computing the decoding table and the value of `strip` on each component
of the ciphertext, and then running the circuit `M`. -/
theorem stripped {O : Type} (M : Program Empty Empty O _) (pl : IsCircuit M) : Cost ((R.slots + R.lb) * (R.la * (R.k2 * 2 + 1)) + M.cost 1) (vec (given R)) (vec fun x => M.run id (fed R x) fun _ => []) := by
  have i0 (i) : Has (vec (given R)) fun x => given R x i := .inl ⟨i, rfl⟩
  exact ((Cost.ent (M := fun x : Job R => Sum.elim (R.decodingTable x.1 (x.2.1 ∘ inl)) (R.strip x.1 ((x.2.2.1 ∘ inr) ∘ inl))) fun
    | inl j, i => C1.op (n := 0) (· + ·) (has_flat (fun a b => i0 (inr (inl (inl a, b)))) _).c1 (C1.dot (fun r => has_flat (fun a b => i0 (inr (inl (inl a, b)))) _) fun r => i0 (inl (i, r)))
    | inr j, i => C1.op (n := 0) (· + ·) (i0 (inr (inr (inr (inl (j, inr i)))))).c1 (C1.dot (fun r => i0 (inr (inr (inr (inl (j, inl r)))))) fun r => i0 (inl (i, r)))).bind
    fun V up t => plain M (fun _ => []) pl V (fed R) fun | inl p => up (i0 (inr (inl (inr p.1, p.2)))) | inr p => hasM t p.1 p.2).le (by simp only [Nat.card_fin, Nat.card_sum, Nat.zero_add]; omega)
/-- If a circuit of `e` gates selects the slots, then an encryption costs at most `a + e + b * h`,
where `h` is the cost of a hash query. -/
theorem sealsAny {a b e : ℕ} (q : R.Writes e) (ok : 8 ≤ R.tb ∧ Room R ∧ R.tb ≤ R.k2 + R.k1 ∧ slim R 0 + (R.lb * wordG (R.k2 + R.k1) R.tb + R.lb * R.tb * 41002) + R.chainLength * 256 + 2 ≤ a ∧
    R.lb * (R.tb + 1) * ((R.k2 + R.la + 1087) / 1088) + (R.maskBlocks - R.slots + R.lb) + (R.lb * R.tb / 17 + 1 + 1 + 1) + R.chainLength ≤ b) (h : ℕ) : R.encryption.withLongTag.EncryptionCost h (a + e + b * h) := by
  obtain ⟨hs, M, pl, cM, r⟩ := q
  refine sealsBy R (e := e) hs (fun W g μ hg hm => ((plain M (fun _ => []) pl W (fun x => Sum.elim (fun p => g x p.1 p.2) (μ x)) fun | inl p => hg p.1 p.2 | inr i => hm i).le cM).out
    (HasM.ent fun j i => .inl ⟨(j, i), funext fun x => (by decide : ∀ a b : Bit, (a = 1 ↔ b = 1) → a = b) _ _ (bit_one.trans (r _ _ _ (j, i)).symm)⟩)) ⟨ok.1, ok.2.1, ok.2.2.1, Nat.le_trans ?_ (Nat.add_le_add_right ok.2.2.2.1 e), ok.2.2.2.2⟩ h
  unfold slim; omega
end ShannonKEM.Gates
