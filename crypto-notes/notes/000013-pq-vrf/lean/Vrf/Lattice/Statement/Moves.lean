import Vrf.Lattice.Spec.Scheme
/-! # Moves keep the first message (proofs.md, section 2), and the deterministic half of Theorem 3 -/
noncomputable section
namespace Vrf.Lattice
open Classical Common Core

/-- What the proofs of this file use of the parameters. The four sets meet it. -/
structure Params.Sized (P : Params) : Prop where
  tests : 8 ∣ P.T ∧ P.T ≤ 64 * P.r6 ∧ (P.r6 = 2 ∨ P.r6 = 4)
  digits : P.L1.logB * P.L1.ℓ ≤ P.L1.logq ∧ P.L2.logB * P.L2.ℓ ≤ P.L2.logq ∧ 0 < P.L1.logB ∧ 0 < P.L2.logB
  /-- Each W of Cut is even. -/
  even : P.L1.logB < P.L1.logq ∧ P.L2.logB < P.L2.logq ∧ 0 < P.L1.ℓ ∧ 0 < P.L2.ℓ
  prime : P.q = P.p * P.Δ + 1 ∧ 0 < P.p ∧ P.p < 256 ^ P.cell
  value : 8 ∣ P.logQ ∧ P.m ∣ 8 ∧ 8 ∣ P.m * P.β ∧ P.β ≤ P.logQ ∧ P.places P.longest < P.logQ ∧ P.longest < 2 ^ 16 ∧ 0 < P.logG
  table : 0 < P.var ∧ 0 < P.κ ∧ 2 * P.Z + 1 < 2 ^ 16
  stream : 32 ≤ P.stream
def Ternary {n : ℕ} (v : Vec n) : Prop := ∀ i k, |v i k| ≤ 1
def Secrets.Small {P : Params} (S : Secrets P) : Prop :=
  Ternary S.s0 ∧ Ternary S.s1 ∧ Ternary S.s2 ∧ Ternary S.s3 ∧ Ternary S.s4 ∧ Ternary S.s5 ∧ Ternary S.k ∧ (∀ a, Ternary (S.e1 a)) ∧
  (∀ a, Ternary (S.e2 a)) ∧ (∀ a, Ternary (S.e3 a)) ∧ (∀ a, Ternary (S.e4 a)) ∧ (∀ a, Ternary (S.e5 a)) ∧ (∀ a, Ternary (S.e6 a)) ∧
  ∀ a, Ternary (S.e7 a)
/-- y + γ·V. -/
def moved {P : Params} (S : Secrets P) (γ : Fin P.T → ℤ) (y : State P) : State P := y + ∑ j, γ j • move S j

/-- One layer of Lemma 3, for any blocks φ: if φ less its masks gains the message of η modulo q_i, and the last masks gain η,
the result gains η. -/
def DigitsMove : Prop := ∀ (M : Masked) (n : ℕ) (φ φ' : Blocks M.ℓ n) (m m' : Blocks (M.ℓ + 1) n) (η : Vec n),
  M.logB * M.ℓ ≤ M.logq → (∀ d i k, φ' d i k - m' d.castSucc i k ≡ φ d i k - m d.castSucc i k + M.message η d i k [ZMOD M.q]) →
  m' (Fin.last _) = m (Fin.last _) + η → ((M.digits (masked m') φ').run ()).1 = ((M.digits (masked m) φ).run ()).1 + η
/-- **Lemma 3.** -/
def StretchMoves : Prop := ∀ (P : Params) (A : Shared P) (S : Secrets P) γ (y : State P), P.Sized →
  (moved S γ y).stretch (.make A S) = y.stretch (.make A S) + fun i => low γ * S.s2 i
/-- One layer of Lemma 4. The end is (c + γ, z'), and h bounds the number of nonzero coefficients of γ in each class. -/
def FanMoves : Prop := ∀ (q Δ p τ r n n' : ℕ) (A : Mat r n n') (e : Blocks r n) (s : Vec n) (s' : Vec n') (c γ : R) (z z' : ℕ → Vec n'),
  q = p * Δ + 1 → r * τ ∣ 256 → Ternary s → (∀ a, Ternary (e a)) → (∀ k, |γ k| ≤ 1 ∧ (γ k ≠ 0 ↔ (c + γ) k % 2 = 1)) →
  (∀ j < τ, z' j = z j + fun i => strided τ j γ * s' i) → let K := Layer.make q A (fanMessage Δ τ r s) e s'
  FanGuard q Δ p τ K (c + γ) z' →
  ∀ j < r * τ, fanLayer q Δ τ K (c + γ) z' j = fanLayer q Δ τ K c z j + fun i => strided (r * τ) j γ * s i
/-- **Lemma 4.** The claim's centres lie within U/2 of w. -/
def SameMessage : Prop := ∀ (P : Params) (A : Shared P) A7 (S : Secrets P) (γ : Fin P.T → ℤ) (y : State P) b n, P.Sized → S.Small →
  (∀ j, Even (y.1 j) ∧ |γ j| ≤ 1) → 1 ≤ n → n ≤ P.longest → let K := Head.make A S; let K7 := Binding.make A7 S
  let claim := prefixClaim P (dot P b S.k) n
  Clear P claim → Guard (moved S γ y) K K7 b claim →
  (∀ j : Fin P.T, (moved S γ y).expand K j = y.expand K j + γ j • S.k) ∧ (moved S γ y).message K K7 b claim = y.message K K7 b claim
/-- Reading inverts writing: a bounded state's body decodes to its c, z and masked Stretch, and ends at 0. -/
def Decodes : Prop := ∀ (P : Params) (K : Head P) (y : State P) body, P.Sized → Bounded y →
  encode P.tables K y.1 y.2.1 y.2.2.1 y.2.2.2 = some body →
  body.length = P.body ∧ decode P.tables K body = ((y.1, y.2.1, y.stretch K), 0)
/-- **Theorem 3, first sentence.** On every table, under every seed and rule, each proof that Prove returns is accepted with
the output of Evaluate. -/
def Correct : Prop := ∀ (P : Params) (rule : Rule) (g : Bytes → P.Stream) seed x rnd, P.Sized →
  fixed g (do let k ← expandSeed P seed; (scheme P rule).fails false k.pk (k, k) x rnd) = pure False
/-- The same in the game: no attacker, with the seed or without, finds a false proof. -/
def NoFalseProof : Prop := ∀ (P : Params) (rule : Rule) n A, P.Sized → let U := (scheme P rule).lasting n true
  ((scheme P rule).system U).chance (rom P) (Scheme.errs U) A = 0
def AllSized : Prop := cat1.Sized ∧ cat3.Sized ∧ cat5.Sized ∧ tight.Sized
end Vrf.Lattice
