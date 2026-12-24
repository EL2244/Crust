import Vrf.Core.Statement.Reductions
import Vrf.Transparency.Quantum.Statement.Hidden
import Vrf.Transparency.Quantum.Statement.Prp
import Vrf.Transparency.Statement.Ideal
import Vrf.Transparency.Statement.IdealCipher
/-! # The assumptions against quantum queries, for an ideal permutation or cipher

Each value is for the assumption's own game. The attacker queries the primitive in both directions, the hashes and the tests in
superposition, and asks for public keys, labels and values by classical requests. Other oracles are tables that do not read the primitive. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Core Vrf.Qrom Fintype
open Quantum (Tabled)

/-- An attacker on a permutation of `F` and further calls, of which `a` marks the oracles. It makes `q` queries in `d` rounds and
`h` classical ones to the permutation and to the calls that `t` marks (tests), `q'`, `d'` and `h'` to those that `u` marks (hashes
of points, with one for each request), and `n` requests. -/
structure Budget {F Q α : Type} {A : Q → Type} (a t u r : Q → Bool) (D : Prog ((Bool × F) ⊕ Q) (Two (fun _ => F) A) α)
    (q d h q' d' h' n : ℕ) : Prop where
  perm : Counted (Sum.elim all a) (Sum.elim all t) 1 q d h D
  hash : Counted (Sum.elim all a) (Sum.elim (fun _ => false) fun c => u c || r c) 1 q' d' h' D
  ask : Law.Calls (Sum.elim (fun _ => false) r) D n
/-- The bound for `n` requests of `r` points each. Keys add `a` values on the input side and `b` on the output side, `μ` points may
share a coset, and `M` is the number of blocks. Requests count as rounds in `W`, and `W'` is the work on hashes. -/
def keyedBound (r μ n : ℕ) (a b M W W' : ℝ) : ℝ := let ε := max (μ / a) (2 / b); let δ := a / M
  √(8 * W * ε) + 3 * (r * n + 1) * ε + (r * n) ^ 2 * (b / M) + W' * (r ^ 2 * W' * δ) ^ μ + (r * W' * δ) ^ μ +
    (r * W') ^ 2 / M + r * W' / M + r ^ 2 * W' * δ
/-- The page's value, for the larger work `W`. -/
def modeFigure (r : ℕ) (W : ℝ) : ℝ := √(16 * W / 2 ^ 128) + (r ^ 2 * W / 2 ^ 128) ^ 3 + r ^ 2 * W / 2 ^ 184 + 1 / 2 ^ 60
/-- Both bounds on an advantage `x`, where `f` is the map of keys on the input side and `g` the one on the output side. -/
def Valued {K F : Type} [AddCommGroup K] [AddCommGroup F] [Fintype K] [Fintype F] (inn out f g : K →+ F) (r q d h q' d' h' n : ℕ)
    (x : ℝ) : Prop := let W := work q (max d (n + 1 : ℕ)) h; let W' := work q' d' (h' + 1 : ℕ)
  (∀ μ, 1 ≤ μ → |x| ≤ keyedBound r μ n (Nat.card f.range) (Nat.card g.range) (card F) W W') ∧
  (Ideal.Sized 128 inn out ∨ Ideal.Sized 136 inn out → r * n ≤ 2 ^ 56 → |x| ≤ modeFigure r (max W W'))
/-- Tests, hashes of inputs and requests for labels. -/
def isTest {H X K : Type} : Tell H X ⊕ K → Bool := Sum.isRight
def isInput {G X Z K : Type} : Tell ((G ⊕ X) ⊕ Z) X ⊕ K → Bool | .inl (.pass (.inl (.inr _))) => true | _ => false
def isLabel {H X K : Type} : Tell H X ⊕ K → Bool | .inl (.label _) => true | _ => false

/-- **One generation of the alternating VRF.** In an odd generation labels are calls of the inverse, so the sides change places. -/
def ModeAlternating : Prop := ∀ (X K S F Z : Type) (V : Z → Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S]
    [Nonempty S] (inn out : K →+ F) (E₀ : Env Z V) (j q d h q' d' h' n : ℕ) D, Whole E₀ →
  Budget Prober.oracle isTest isInput isLabel D q d h q' d' h' n →
  Valued inn out (if j.bodd then out else inn) (if j.bodd then inn else out) 1 q d h q' d' h' n (Ideal.ideally fun P =>
    fresh (Alternating.labelling (S := S) (Ideal.keyed inn out P)) (world (X := X) (.random Alternating.keyLaw) (fun _ => unif F) E₀) j
      (Ideal.fixing P D))
/-- **One generation of the anchored directory.** -/
def ModeAnchored : Prop := ∀ (X K S F C Sd Pf Z : Type) (V : Z → Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S]
    [Nonempty S] [Fintype Sd] [Nonempty Sd] (inn out : K →+ F) (E₀ : Env Z V) (j q d h q' d' h' n : ℕ) D, Whole E₀ →
  Budget Prober.oracle isTest isInput isLabel D q d h q' d' h' n →
  Valued inn out inn out 1 q d h q' d' h' n (Ideal.ideally fun P =>
    fresh (Anchored.labelling (Ideal.keyed inn out P)) (anchoredWorld (X := X) (S := S) (C := C) (P := Pf) (Sd := Sd) E₀) j
      (Ideal.fixing P D))
/-- **Entry keys.** The number of keys is no factor of the first term. -/
def ModeSealing : Prop := ∀ (X K S F C Sd Pf Z : Type) (V : Z → Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S]
    [Nonempty S] [Fintype Sd] [Nonempty Sd] (inn out : K →+ F) (E₀ : Env Z V) (q d h q' d' h' n : ℕ) D, Whole E₀ →
  Budget Sum.isLeft (fun _ => false) (· matches .inl (.inl (.inl (.inr (.inl _))))) Sum.isRight D q d h q' d' h' n →
  Valued inn out inn out 4 q d h q' d' h' n (Ideal.ideally fun P =>
    sealing (anchoredWorld (X := X) (S := S) (C := C) (P := Pf) (Sd := Sd) E₀) further (fun k => Ideal.keyed inn out P k)
      (Ideal.fixing P D))
/-- **An ideal cipher with tests.** Requests are free, even in superposition. A query may make `j` calls of the cipher or tests. -/
def ModeBlock : Prop := ∀ (K B Q : Type) (A : Q → Type) [Fintype B] [Fintype K] [Nonempty K] (E : Env Q A) (j q d h : ℕ) D,
  Tabled E all → Counted all (fun | .inl _ | .inr (.inr (.inr _)) => true | _ => false) j q d h D →
  |Block.ideally fun (C : K → Equiv.Perm B) => prp E (fun k => C k) (Block.fixing C D)| ≤ √(work (j * q) d h / card K)

/-- **Naming a point with two keys,** at any point `h` and value `c`, among `m` that the output lists. -/
def DoublesKeyed : Prop := ∀ (F K Q : Type) (A : Q → Type) [AddCommGroup F] [AddCommGroup K] [Fintype F] [Fintype K] (inn out : K →+ F)
    (E : Env Q A) (j q d h m κ : ℕ) (D : Prog _ _ (List (F × F))), Ideal.Sized κ inn out → κ ≤ 136 → Tabled E all →
  Counted all Sum.isLeft j q d h D → Leaves (·.length ≤ m) D →
  (Ideal.ideally fun P => doubles (fun p k => Ideal.keyed inn out P k p.1 = p.2) E (Ideal.fixing P D)) ≤
    work (j * q) d (h + 3 * m : ℕ) / 2 ^ (320 - κ)
/-- **Naming a public key of the AES form with two keys,** at any `β`. -/
def DoublesBlock : Prop := ∀ (X K S B Q : Type) (A : Q → Type) [AddCommGroup B] [Fintype B] [Fintype K] [Nonempty K] [Fintype S]
    [Nonempty S] (p : Block.Padding X B) (E : Env Q A) (j q d h m : ℕ) (D : Prog _ _ (List (Block.Pub S B))),
  card K ≤ card B → Tabled E all → Counted all Sum.isLeft j q d h D → Leaves (·.length ≤ m) D →
  (Block.ideally fun (C : K → Equiv.Perm B) => doubles (Block.labelling C p).opens E (Block.fixing C D)) ≤
    2 * work (j * q) d (h + 3 * m : ℕ) / card B
/-- The values stay below 1/2 up to the work 2^121 and pass it at 2^122 for Ascon, and the root for AES reaches it at 2^126. -/
def ModeFigures : Prop := (∀ r ≤ 4, ∀ W : ℝ, 0 ≤ W → W ≤ 2 ^ 121 → modeFigure r W ≤ 1 / 2) ∧ (∀ r, 1 / 2 < modeFigure r (2 ^ 122)) ∧
  √(2 ^ 126 / 2 ^ 128 : ℝ) = 1 / 2
end Vrf.Transparency.Post
