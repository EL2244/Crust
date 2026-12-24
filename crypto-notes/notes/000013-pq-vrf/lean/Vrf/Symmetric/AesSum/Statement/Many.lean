import Vrf.Symmetric.AesSum.Statement
/-! # The quantum bound for many users -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Quantum Vrf.Core Setting

namespace Setting
variable (C : Setting) (m : ℕ)
/-- m owners with independent keys and seeds. A request names an owner and an input. -/
@[reducible] def crowd : System C.Call C.Ans where
  Pub := Fin m → C.PK
  σ := Fin m → C.K
  Entry := Fin m × C.In
  Out := C.X
  Act := Empty
  Ans _ := Unit
  start := do
    let k ← sample (unif (Fin m → C.K)); let s ← sample (unif (Fin m → C.Seed))
    let y ← each m fun u => C.pair call (C.aes (k u)) (s u); pure (fun u => (s u, y u), k)
  output pk e k := some <$> C.value call (C.aes (k e.1)) (pk e.1) e.2
  act _ a := a.elim
  done _ _ := true
  opens _ _ := False
/-- The simulator shows uniform public keys and passes oracle calls on. -/
def sims : (C.crowd m).Sim where
  τ := Unit
  Z := Empty
  V _ := Unit
  ν _ := .pure ()
  start := (·, ()) <$> sample (unif (Fin m → C.PK))
  oracle x _ := (·, ()) <$> left (left (call x))
  defined _ _ := pure true
  agrees a := a.elim
  act a := a.elim
  keeps a := a.elim
/-- The calls below a reduction: the oracles, and m permutations under test. -/
abbrev Boxes : C.Call ⊕ Fin m × C.X → Type := Two C.Ans fun _ => C.X
def ups (x : C.Call) : Prog _ (C.Boxes m) (C.Ans x) := call (R := C.Boxes m) (.inl x)
def boxes (u : Fin m) (x : C.X) : Prog _ (C.Boxes m) C.X := call (R := C.Boxes m) (.inr (u, x))
/-- Core.prp for m keys: tell the cipher under m independent keys from m independent permutations. -/
def prps (D : Prog _ (C.Boxes m) Prop) : ℝ :=
  C.world.Pr (do let k ← sample (unif (Fin m → C.K)); D.via fun | .inl y => call y | .inr x => C.aes (k x.1) x.2) -
  C.world.Pr (do let π ← sample (unif (Fin m → Equiv.Perm C.X)); D.via fun | .inl y => call y | .inr x => pure (π x.1 x.2))
/-- The distinguisher runs the real game on its permutations. -/
def tellers : Code (Fin m → C.PK) (Two C.Ans (C.crowd m).Reply) Prop Unit (C.Boxes m) Prop where
  σ := Fin m → C.PK
  first _ := do
    let s ← sample (unif (Fin m → C.Seed)); let y ← each m fun u => C.pair (C.ups m) (C.boxes m u) (s u)
    pure (fun u => (s u, y u), fun u => (s u, y u))
  host
    | .inl x, s => (·, s) <$> C.ups m x
    | .inr (.output e), s => (fun v => (some v, s)) <$> C.value (C.ups m) (C.boxes m e.1) (s e.1) e.2
    | .inr (.act a), _ => a.elim
    | .inr (.peek p), _ => p.elim
  last a _ := pure a
/-- As Meets, where n counts the requests to all owners. -/
structure MeetsAll (A : (C.crowd m).Player Prop) (q d h n : ℕ) : Prop where
  (counted : ∀ pk, Qrom.Counted (C.crowd m).mark C.hashes 1 q d h (A pk)) (ask : ∀ pk, Law.Calls C.requests (A pk) n)
end Setting

/-- **The quantum bound for m + 1 users.** Each further key counts as one more edge, and no term takes the factor m. -/
def ManyUsers : Prop := ∀ (C : Setting) m (A : (C.crowd (m + 1)).Player Prop) q d h n t, C.MeetsAll _ A q d h n → 1 ≤ t →
  let W := work q d (h + n + 1); 2 * t * (2 * (n + m) + 2) < Fintype.card C.X → 2 * W * (C.N + 2) < C.N ^ 2 →
  (C.sims _).delta C.world (fun _ => unif C.X) A ≤
    |C.prps _ ((C.tellers _).run A ())| + C.cycles W + C.trees t W + C.forest t (n + m)
/-- For blocks of 128 bits, and at most 2^64 requests and further keys in all. -/
def ManyUsers128 : Prop := ∀ (C : Setting) m (A : (C.crowd (m + 1)).Player Prop) q d h n, C.MeetsAll _ A q d h n →
  Fintype.card C.X = 2 ^ 128 → n + m ≤ 2 ^ 64 → let W := work q d (h + n + 1); W ≤ 2 ^ 128 / 16 →
  (C.sims _).delta C.world (fun _ => unif C.X) A ≤ |C.prps _ ((C.tellers _).run A ())| + 3 * W / 2 ^ 128 + 1 / 2 ^ 54
/-- As TellerLifts, with one hash of a seed and two calls of a permutation for each key. -/
def TellersLift : Prop := ∀ (C : Setting) m
  (A : Attacker (Fin m → C.PK) (C.Call ⊕ (C.crowd m).Ask) (Two C.Ans (C.crowd m).Reply) Prop) q d c n j,
  A.Caps Sum.isLeft 1 q d c → (∀ pk, Law.Calls C.requests (A.shadow pk) n) → (∀ s, Law.Calls (fun _ => true) (C.base s) j) →
  C.MeetsAll m A.shadow q d c n ∧ (C.sims m).Still (fun _ => unif C.X) 1 ∧
    Lifts (fun p => (C.tellers m).run p) A Sum.isLeft (Law.Plain Sum.isLeft · 1) q d (m * j + n + c) ∧
    Law.Calls Sum.isRight ((C.tellers m).run A.shadow ()) (2 * n + 2 * m)
end Vrf.Symmetric.AesSum
