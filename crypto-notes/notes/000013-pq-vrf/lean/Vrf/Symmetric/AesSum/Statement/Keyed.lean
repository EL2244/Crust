import Vrf.Symmetric.AesSum.Statement
import Vrf.Symmetric.Statement.Frame
/-! # Theorem 4 and the quantum bound in the games of the common frame -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Quantum Vrf.Core Setting

namespace Setting
variable (C : Setting)
/-- The AES-sum function under its key, which is the offset. -/
@[reducible] def keyed : Keyed C.Call C.Ans C.K :=
  ⟨C.PK, C.K, C.In, C.X, C.values.start, fun pk k x => C.value call (C.aes k) pk x, id⟩
/-- A player of the frame's game, with any input x and no listed value added to its last word. -/
def padded (x : C.In) (B : C.keyed.values.guessing.Player (List C.K)) : C.Sys.Player C.Word :=
  fun pk => (·, x, []) <$> B pk
/-- The distinguisher runs the real game on its permutation. It answers a test of the key g by two runs of the cipher under g,
and accepts g if both blocks are those of the public key. -/
def prober : Code C.PK (Two C.Ans C.keyed.tested.Reply) Prop Unit C.Boxed Prop where
  σ := C.PK × C.X
  first _ := do
    let s ← sample (unif C.Seed); let c ← (left (C.base s)).via C.up
    let y := (← C.box c, ← C.box (c + C.one)); pure ((s, y), (s, y), c)
  host
    | .inl x, s => (·, s) <$> C.up x
    | .inr (.output x), s => (fun v => (some v, s)) <$> C.value C.up C.box s.1 x
    | .inr (.act a), _ => a.elim
    | .inr (.peek g), s => (·, s) <$> do
      let y := (← (C.aes g s.2).via C.up, ← (C.aes g (s.2 + C.one)).via C.up); pure (if y = s.1.2 then some g else none)
  last a _ := pure a
/-- The chance that another key gives the two blocks of an honest public key. -/
def second : ℝ := C.world.Pr do
  let y ← C.values.start
  anyOf Finset.univ.toList fun g => (g ≠ y.2 ∧ · = y.1.2) <$> C.pair call (C.aes g) y.1.1
/-- As Meets, where the queries may also be tests of keys. -/
structure Probes (B : C.keyed.tested.Player Prop) (q d h n : ℕ) : Prop where
  (counted : ∀ pk, Qrom.Counted C.keyed.tested.mark C.hashes 1 q d h (B pk)) (ask : ∀ pk, Law.Calls C.requests (B pk) n)
/-- The frame's telling game, with a uniform public key and uniform values on the ideal side. -/
abbrev telling (B : C.keyed.tested.Player Prop) : ℝ := C.keyed.telling C.world (unif C.PK) (unif C.X) B
end Setting

/-- The frame's listing game is a case of the game of Theorem 4, with the same counts. -/
def InFrame : Prop := ∀ (C : Setting) (x : C.In) (B : C.keyed.values.guessing.Player (List C.K)),
  C.keyed.listing C.world B = C.Sys.chance C.world C.lists (C.padded x B) ∧
  ∀ h n g, (∀ pk, Law.Calls C.hashes (B pk) h) → (∀ pk, Law.Calls C.requests (B pk) n) → (∀ pk, Law.Calls C.guesses (B pk) g) →
    C.Budget (C.padded x B) h n g 0
/-- **The quantum bound with tests of keys.** Tests add the chance of a second key, and the chance that some key fits two uniform
blocks. -/
def Telling : Prop := ∀ (C : Setting) (B : C.keyed.tested.Player Prop) q d h n t, C.Probes B q d h n → 1 ≤ t →
  let W := work q d (h + n + 1); 2 * t * (2 * n + 2) < Fintype.card C.X → 2 * W * (C.N + 2) < C.N ^ 2 →
  C.telling B ≤ |prp C.world C.aes (C.prober.run B ())| + C.cycles W + C.trees t W + C.forest t n +
    C.second + Fintype.card C.K / C.N ^ 2
/-- The same for keys and blocks of 128 bits. -/
def Telling128 : Prop := ∀ (C : Setting) (B : C.keyed.tested.Player Prop) q d h n, C.Probes B q d h n →
  Fintype.card C.X = 2 ^ 128 → Fintype.card C.K = 2 ^ 128 → n ≤ 2 ^ 64 → let W := work q d (h + n + 1); W ≤ 2 ^ 128 / 16 →
  C.telling B ≤ |prp C.world C.aes (C.prober.run B ())| + C.second + 3 * W / 2 ^ 128 + 1 / 2 ^ 54
/-- As TellerLifts. A run of the cipher makes at most e oracle calls, so a query or a test makes at most max 1 (2 e). -/
def ProberLifts : Prop :=
  ∀ (C : Setting) (A : Attacker C.PK (C.Call ⊕ C.keyed.tested.Ask) (Two C.Ans C.keyed.tested.Reply) Prop) q d c n j e,
  A.Caps C.keyed.tested.mark 1 q d c → (∀ pk, Law.Calls C.requests (A.shadow pk) n) →
  (∀ s, Law.Calls (fun _ => true) (C.base s) j) → (∀ k x, Law.Calls (fun _ => true) (C.enc k x) e) → let r := max 1 (2 * e)
  C.Probes A.shadow q d c n ∧ (C.keyed.blank (unif C.PK)).Still (fun _ => unif C.X) 1 ∧
    Lifts (fun p => C.prober.run p) A Sum.isLeft (Law.Plain Sum.isLeft · r) q d (j + n + r * c) ∧
    Law.Calls Sum.isRight (C.prober.run A.shadow ()) (2 * n + 2)
end Vrf.Symmetric.AesSum
