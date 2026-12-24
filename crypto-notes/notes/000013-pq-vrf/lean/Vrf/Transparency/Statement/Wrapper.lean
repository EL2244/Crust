import Vrf.Transparency.Statement.ListProof
import Vrf.Vole.Statement.Quantum
/-! # The list proof in its wrapper (proofs.md, section 1: the wrapper, Theorem 1 and Hiding) -/
noncomputable section
namespace Vrf.Transparency.Lists
open Classical Fintype Vrf.Vole
section
variable {K X R J W : Type} [Field K] [Algebra F2 K] [Fintype K] [Fintype W] {z : Size} (L : Lists K X R J W z)
/-- The simulator's messages: the pads alone. -/
def blank : L.rel.Say := ((), fun u l => (z.steps[l.length - 1]?).elim (0 : Fin 2 → K) (pads u))
/-- At each list of challenges the honest messages are the simulator's at shifted pads. So each is uniform. -/
def Padded : Prop := ∀ s w l, ∃ δ : z.Pad → K, ∀ u, L.rel.said ((L.say s w).2 u) l = L.rel.said (L.blank.2 (u + δ)) l
/-- Where the key is made of bits, `True` speaks of the Boolean circuit. -/
def OnBits : Prop := ∀ s x (κ : Bits J), (∀ j, L.key j x = algebraMap F2 K (κ j)) →
  (L.True s x ↔ (∀ k, L.quad s k x = 0) ∧ (∀ k, L.high s k x = 0) ∧ ∀ i, (L.circuit s).Accepts κ (L.rows s i))
end

variable (F : Whole) {T R J W : Type} [Fintype T] [Fintype W] {z : Size} (L : Lists F.G.K (Empty ⊕ T) R J W z)
/-- d-symmetric's proof on one tree, with the tree and sizes of `F`, a witness of bits `T`, four lines and one more mask for each pad. The
coins and the salt are fresh, and the first digest hashes the statement. -/
@[reducible] def wrap : Whole :=
  { F with Tail := T, Pad := z.Pad, R := L.rel, ln := 4, co := .fresh, sa := .bare (.refl _), finT := inferInstance, finP := inferInstance
           z := { F.z with Salt := F.z.Sent, binds := true, finSalt := inferInstance, neSalt := inferInstance } }
/-- Bits in K. -/
abbrev inK (K : Type) {X : Type} [Field K] [Algebra F2 K] (w : Bits X) : X → K := fun k => algebraMap F2 K (w k)
variable {F} in
/-- A relation that the list proof serves: `fill` computes the committed string from a witness, and `read` goes back. -/
structure Use (Wit : Type) where
  (rel : L.St → Wit → Prop) (fill : L.St → Wit → Bits T) (read : Bits T → Option Wit)
  honest : ∀ s w, rel s w → L.True s (inK _ (Sum.elim 0 (fill s w))) ∧ read (fill s w) = some w
variable {F L} {Wit : Type}
/-- The simulator sends pads, and a guess at the string is read as a guess at the witness. -/
def Use.outer (U : L.Use Wit) : Outer (S := (wrap F L).S) L.rel L.St Wit Wit where
  st := id
  rel := U.rel
  wit s w := pure (Sum.elim 0 (U.fill s w), L.say s (Sum.elim 0 (U.fill s w)))
  fake _ := pure L.blank
  secret := id
  proj := U.read
  read _ _ _ _ _ x := U.read (x ∘ .inr)
def Use.system (U : L.Use Wit) := (wrap F L).system U.outer
/-- Every string that meets `True` is read as a witness. -/
def Use.Reads (U : L.Use Wit) : Prop := ∀ s (x : Bits (Empty ⊕ T)), L.True s (inK _ x) → ∃ w ∈ U.read (x ∘ .inr), U.rel s w
/-- No honest string is zero. -/
def Use.Nonzero (U : L.Use Wit) : Prop := ∀ s w, U.rel s w → U.fill s w ≠ 0
variable (F L)
/-- The relation `True` itself. -/
def itself : L.Use (Bits T) := ⟨fun s w => L.True s (inK _ (Sum.elim 0 w)), fun _ w => w, some, fun _ _ h => ⟨h, rfl⟩⟩
/-- The page's sizes: K has `2^128` elements, the last challenge 121 bits, seeds and the salt 128 bits, hashes 256 bits, and the
degree with the proof of work is 9 with 9 bits (Ascon) or 15 with 10 bits (AES). -/
structure Sized : Prop where
  (exact : F.G.Exact) (field : card F.G.K = 2 ^ 128) (chal : card F.G.Chal = 2 ^ 121)
  work : F.z.num = 1 ∧ (F.dm + 1 = 9 ∧ F.z.den = 2 ^ 9 ∨ F.dm + 1 = 15 ∧ F.z.den = 2 ^ 10)
  (seed : card F.Seed = 2 ^ 128) (sent : card F.z.Sent = 2 ^ 128) (groups : 0 < F.G.τ)
  (digest : 2 ^ 256 ≤ card F.z.D) (com : 2 ^ 256 ≤ card F.Com)
/-- The key commitments have the degree of `F` and force bits, and the key bits are affine. -/
structure Fit : Prop where
  (key : ∀ j, LineDeg 1 (L.key j)) (quad : ∀ s k, LineDeg 2 (L.quad s k)) (high : ∀ s k, LineDeg (F.dm + 1) (L.high s k))
  bits : ∀ s x, (∀ k, L.quad s k x = 0) → (∀ k, L.high s k x = 0) → ∀ i, x i ^ 2 = x i
end Vrf.Transparency.Lists

namespace Vrf.Transparency
open Vrf.Vole Transparency.Lists
/-- **Theorem 1.** Every accepted list proof yields a witness that opens the keys and under which every row is accepted, beside
`n` simulated proofs and for `m` checks. `N` counts the queries with those of the verifier and the simulator. -/
def Theorem1 : Prop := ∀ (F : Whole) (T R J W Wit : Type) [Fintype T] [Fintype W] (z : Size)
  (L : Lists F.G.K (Empty ⊕ T) R J W z) (U : L.Use Wit), Sized F → Fit F L → U.Reads → U.system.Extracts Pt.law fun q n m =>
    let N : ℝ := q + (n + m) * nv (wrap F L).S L.rel; 3 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256
/-- **Soundness against quantum queries:** `q` of them in `d` rounds and `h` classical ones, beside any side world. `W` is the work, and
the digests of the transcript cost the terms of `Select.chainBound`. -/
def Theorem1Quantum : Prop := ∀ (F : Whole) (T R J W Wit : Type) [Fintype T] [Fintype W] (z : Size)
  (L : Lists F.G.K (Empty ⊕ T) R J W z) (U : L.Use Wit) (G : Type) (RG : G → Type) (E : Common.Env G RG) a B q d h,
  Sized F → Fit F L → U.Reads → Quantum.Tabled E a → Qrom.Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
  U.system.sound (Nizk.rom E Pt.law) B ≤ let W := work (wrap F L).S L.rel q d h
    W / 2 ^ 129 + Select.chainBound W (3 / 2 ^ 128) (2 ^ 256) (z.steps.length + 4)
/-- That bound for a rotation of `2^18` Ascon labels, which takes at most 1,058 rounds. -/
def QuantumFigure : Prop := ∀ (W : ℝ) (r : ℕ), 0 ≤ W → r ≤ 1058 →
  let b := W / 2 ^ 129 + Select.chainBound W (3 / 2 ^ 128) (2 ^ 256) (r + 4)
  (W ≤ 2 ^ 117 → b ≤ 1 / 2) ∧ (W ≤ 2 ^ 100 → b ≤ 4 * W / 2 ^ 128)
/-- **Hiding.** The simulator has no witness. It fails on a right guess at the witness, or with this chance, where `t` bounds the
proofs that share a salt and `stuck` is the chance that no counter passes. -/
def Hiding : Prop := ∀ (F : Whole) (T R J W Wit : Type) [Fintype T] [Fintype W] (z : Size)
  (L : Lists F.G.K (Empty ⊕ T) R J W z) (U : L.Use Wit), Sized F → Fit F L → U.Nonzero → 128 ≤ Fintype.card T → 0 < F.t →
  U.system.Hides Pt.law fun q n => let N : ℝ := q + 2 * n * nv (wrap F L).S L.rel
    F.t * q / 2 ^ 128 + n.choose (F.t + 1) / (2 ^ 128) ^ F.t + n * F.faker.stuck + 4 * N ^ 2 / 2 ^ 256
end Vrf.Transparency
