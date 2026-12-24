import Vrf.Vole.Statement.Cipher
import Vrf.Vole.Count.Statement
import Vrf.Vole.Aes.Statement.Bounds
/-! # The AES trees are sound for an ideal cipher

The count of openings of designs/d-symmetric/proofs.md, section 10. -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Common Finset Equiv Cipher

/-- The ciphers that the count uses: one for each level of each tree, and the first three of its leaves. -/
abbrev Slot (G : Gadget) := Σ i : Fin G.τ, Fin (G.n i) ⊕ Fin 3
/-- Each commitment is cut from equally many pairs of blocks. -/
def Level {Com : Type} [Fintype Com] (cut : Blk × Blk → Com) : Prop := ∀ y, #{z | cut z = y} * Fintype.card Com = 2 ^ 256

section
variable (G : Gadget) (Tail Pad : Type) {Com : Type} [Fintype Tail] [Fintype Pad] [Fintype Com] [Inhabited Com] (dm ln : ℕ)
  (R : Rel G.K (Fin 128 ⊕ Tail) Pad) (cut : Blk × Blk → Com)
variable {G Tail Pad dm ln R} in
/-- On the tables g and under the salt σ, the nodes and the commitments of the leaves are those of the ciphers E. Nothing is
asked of the rest of a leaf's output, or of the labels. -/
def Ciphers {Z : Type} {V : Z → Type} (O : Ops (S := G.lean (Fin 128) Tail Pad Com dm ln) R Z V) (g : (z : Z) → V z) (σ : O.Salt)
    (E : Slot G → Perm Blk) : Prop :=
  (∃ T, O.T = leanTrees G T ∧ ∀ i (t : Fin (G.n i)) j s, val g (T σ i t j s) = E ⟨i, .inl t⟩ (s + idx j) + orth s) ∧
  ∀ i j s, (val g (O.leaf σ i j s)).1 =
    cut (E ⟨i, .inr 0⟩ (s + idx j) + E ⟨i, .inr 1⟩ (s + idx j), E ⟨i, .inr 0⟩ (s + idx j) + E ⟨i, .inr 2⟩ (s + idx j))
/-- With the ciphers E, every first message has at most W points, whatever the other hashes are. -/
def Few (E : Slot G → Perm Blk) (W : ℝ) : Prop :=
  ∀ (Z : Type) (V : Z → Type) (O : Ops (S := G.lean (Fin 128) Tail Pad Com dm ln) R Z V) g σ, Ciphers cut O g σ E →
    ∀ F, ((Count.pointSet O g σ F).ncard : ℝ) ≤ W
/-- The share of the lists of independent permutations for which that fails. -/
def risk (W : ℝ) : ℝ := Core.mass (unif (Slot G → Perm Blk)) {E | ¬ Few G Tail Pad dm ln R cut E W}
/-- The same for one ideal AES-128 (the first table), whose keys are values of the salt's permutation in an ideal AES-256
(the second table) at the distinct points e. -/
def riskDerived {Salt : Type} [Fintype Salt] (e : Slot G ↪ Blk) (σ : Salt) (W : ℝ) : ℝ :=
  Core.mass (unif ((Blk → Perm Blk) × (Salt → Perm Blk)))
    {ω | ¬ Few G Tail Pad dm ln R cut (fun k => ω.1 (ω.2 σ (e k))) W}
end

/-- The chance that some tree has more than 6M·N openings, or that two are not ordinary. -/
def err (G : Gadget) (Y : ℝ) (M : ℕ) (x l : Fin G.τ → ℕ) : ℝ :=
  ∑ i, (aes Y).wide M (G.n i + 1) + ∑ i, ∑ j with j < i, (aes Y).odd M (x i) (l i) (G.n i + 1) * (aes Y).odd M (x j) (l j) (G.n j + 1)
/-- Both bounds, for a gadget, a number Y of commitments, a bound W on points and an error ε. -/
def Holds (G : Gadget) (Y : ℕ) (W ε : ℝ) : Prop :=
  ∀ (Tail Pad Com : Type) [Fintype Tail] [Fintype Pad] [Fintype Com] [Inhabited Com] (dm ln : ℕ)
    (R : Rel G.K (Fin 128 ⊕ Tail) Pad) (cut : Blk × Blk → Com), Level cut → Fintype.card Com = Y →
    risk G Tail Pad dm ln R cut W ≤ ε ∧
    ∀ (Salt : Type) [Fintype Salt] (e : Slot G ↪ Blk) (σ : Salt), riskDerived G Tail Pad dm ln R cut e σ W ≤ ε

/-- The count with free parameters. Tree i has 2^(n i + 1) leaves and blocks of 2^(l i) leaves. W is at least the product of
Lemma B's bounds with any one of them replaced by 6M·N. -/
def Count : Prop := ∀ (G : Gadget) (Y M : ℕ) (x l : Fin G.τ → ℕ) (W : ℝ), 0 < G.τ → M < 1024 →
  (∀ i, 2 ≤ l i ∧ l i ≤ G.n i ∧ G.n i < 128 ∧ M ≤ x i ∧ x i ≤ 512) →
  (∀ k, ((6 * M * 2 ^ (G.n k + 1) * ∏ i ∈ univ.erase k, usual M (x i) (l i) (G.n i + 1) : ℕ) : ℝ) ≤ W) →
  Holds G Y W (err G Y M x l)

/-- τ trees share b bits as equally as they can, the deeper ones first. -/
def Shares (G : Gadget) (τ b : ℕ) : Prop := G.τ = τ ∧ ∀ i, G.n i + 1 = b / τ + if i.val < b % τ then 1 else 0
/-- With τ trees, b bits of challenge and commitments of c bits or more, there are at most 2^B points except with chance 2^-140. -/
def At (τ b c : ℕ) (B : ℝ) : Prop := ∀ G, Shares G τ b → ∀ c' ≥ c, Holds G (2 ^ c') (2 ^ B) (2 ^ (-140 : ℝ))
/-- The crate's three sets: recommended, fast and slow. -/
def Crate : Prop := At 9 112 136 122.5 ∧ At 14 117 152 128 ∧ At 7 109 136 118.7
/-- The rows of calc.out with AES trees and a budget of 1 ms or more. -/
def Sets : Prop := ∀ s ∈ [(11, 115), (11, 114), (10, 114), (10, 112), (9, 112), (8, 110), (7, 110), (7, 109), (7, 106), (5, 104)],
  At s.1 s.2 136 126.3
/-- The sets within 0.5 ms, with the longer commitments where the count needs them. -/
def Quick : Prop := At 14 117 152 128.8 ∧ At 11 113 136 128.8
/-- Up to twelve trees and 116 bits need no longer commitments, for trees of 2^3 to 2^22 leaves. -/
def Edge : Prop := ∀ τ ≤ 12, ∀ b ≤ 116, 3 ≤ b / τ → b ≤ 22 * τ → At τ b 136 128.8

/-- The tables of the proof with AES trees: the hashes h, AES-128 and AES-256. -/
def tables (P : Params) (h : (z : Cipher.Pt P) → z.Ans) (ω : (Blk → Perm Blk) × (Dg → Perm Blk)) : (z : Z P) → V P z
  | .inl z => h z
  | .inr (.inl x) => Core.both (ω.1 x.1) x.2
  | .inr (.inr x) => Core.both (ω.2 x.1) x.2
/-- For the proof of lean.c and the crate: under each salt, the ciphers leave some first message more than W points, for some
hashes, with chance at most ε. -/
def InUse : Prop := ∀ (P : Params) (W ε : ℝ), P.Ok → Holds P.G (2 ^ P.c) W ε → ∀ σ : Dg,
  Core.mass (unif ((Blk → Perm Blk) × (Dg → Perm Blk)))
    {ω | ∃ h F, W < (Count.pointSet (ops P) (tables P h ω) σ F).ncard} ≤ ε
/-- In a set that meets At, each salt has at most 2^B points for every first message and all hashes,
except with chance 2^-140 over the two ciphers. -/
def Used : Prop := ∀ (P : Params) τ b c B, P.Ok → Shares P.G τ b → c ≤ P.c → At τ b c B → ∀ σ : Dg,
  Core.mass (unif ((Blk → Perm Blk) × (Dg → Perm Blk)))
    {ω | ∃ h F, (2 : ℝ) ^ B < (Count.pointSet (ops P) (tables P h ω) σ F).ncard} ≤ 2 ^ (-140 : ℝ)
end Vrf.Vole.Aes
