import Vrf.Vole.Aes.Proof.InUse
/-! # All cipher keys of one proof have distinct addresses -/
noncomputable section
namespace Vrf.Vole.Aes
open Cipher

/-- The keys of a proof: one for each level of each tree, one for each block of its leaves with the pad, and two for each label. -/
abbrev Key (P : Params) := (Σ i, Fin (P.G.n i)) ⊕ (Σ i, Fin (blocks P i + 1)) ⊕ P.G.E × Fin 2
def keyAt (P : Params) : Key P → ℕ
  | .inl x => nodeAt x.1 (x.2 + 1) | .inr (.inl x) => leafAt x.1 x.2 | .inr (.inr x) => labelAt (P.eno x.1) x.2
theorem keys_apart (P : Params) (ok : P.Ok) : Function.Injective fun k => num (keyAt P k) := by
  have w := ok.weights
  have b (i) : blocks P i < 2 ^ 20 := by
    have : (P.dm + 4) * (P.G.n i + 1) ≤ 128 * 22 := Nat.mul_le_mul ok.masks (ok.depth i)
    have := ok.short
    unfold blocks; omega
  have t := ok.trees
  have lt (k) : keyAt P k < 2 ^ 128 := by
    rcases k with ⟨i, n⟩ | ⟨i, n⟩ | ⟨e, n⟩ <;> have := n.2 <;> simp only [keyAt, nodeAt, leafAt, labelAt]
    · have := i.2; have := ok.depth i; omega
    · have := i.2; have := b i; omega
    · have := ok.few e; omega
  intro k k' h
  have e := num_inj (lt k) (lt k') h
  rcases k with ⟨i, n⟩ | ⟨i, n⟩ | ⟨i, n⟩ <;> rcases k' with ⟨j, m⟩ | ⟨j, m⟩ | ⟨j, m⟩ <;> have := n.2 <;> have := m.2 <;>
    simp only [keyAt, nodeAt, leafAt, labelAt] at e
  all_goals first | have := ok.few i | (have := i.2; have := b i; have := ok.depth i)
  all_goals first | have := ok.few j | (have := j.2; have := b j; have := ok.depth j)
  all_goals first | omega | skip
  · obtain rfl : i = j := Fin.ext (by omega)
    rw [show n = m from Fin.ext (by omega)]
  · obtain rfl : i = j := Fin.ext (by omega)
    rw [show n = m from Fin.ext (by omega)]
  · rw [ok.eno (show P.eno i = P.eno j by omega), show n = m from Fin.ext (by omega)]
/-- The hash of a label is the sum of two ciphers under the two keys of its product. -/
theorem label_keys (P : Params) (h ω) (σ : Dg) (c e l) (m : P.S.Mask) (k : mno P m < 128) :
    val (tables P h ω) ((ops P).hash σ c e l) m =
      (ω.1 (ω.2 σ (num (keyAt P (.inr (.inr (e, 0)))))) l + ω.1 (ω.2 σ (num (keyAt P (.inr (.inr (e, 1)))))) l) ⟨_, k⟩ :=
  dif_pos k
/-- The premises of Facts hold for each tree of 2^(n + 1) leaves under independent permutations, with commitments of c bits. -/
theorem model (G : Gadget) (i : Fin G.τ) (h : G.n i < 128) {c : ℕ} (hc : c ≤ 256) :
    ∃ (F : Form Blk) (tab : (Slot G → Equiv.Perm Blk) → Tab Blk (Bits (Fin c))), F.D = G.n i + 1 ∧
      Rand tab F.D (aes (2 ^ c)).p (aes (2 ^ c)).q 1024 ∧ 0 ≤ (aes (2 ^ c)).q ∧ 1 ≤ Fintype.card Blk * (aes (2 ^ c)).p := by
  refine ⟨form (G.n i + 1) h, tabOf (cutAt c) i, rfl, ?_, by unfold aes; positivity, by rw [card_blk]; norm_num [aes]⟩
  simpa [form] using rand (cutAt c) (level_cutAt hc) i
end Vrf.Vole.Aes
