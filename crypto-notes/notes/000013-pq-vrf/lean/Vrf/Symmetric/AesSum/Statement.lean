import Vrf.Core.Statement
import Vrf.Qrom.Statement.Counted
/-! # The AES-sum function (designs/d-symmetric/proofs.md, Theorem 4, and the quantum bound of section 8)

Blocks form a finite group in which x + x = 0. The cipher and the hash of seeds are fixed functions, or are computed from
oracles that read one draw of any distribution, such as an ideal cipher. The hash of inputs is a random oracle beside them. -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Quantum Vrf.Core

/-- Keys K, blocks X, seeds and inputs. enc is the cipher, base the hash c of a seed, and one the step from c to c + 1. -/
structure Setting where
  (Q : Type) (R : Q → Type) (Ω K X Seed In : Type) [keys : Fintype K] [key : Nonempty K] [blocks : Fintype X]
  [group : AddCommGroup X] [seeds : Fintype Seed] [seed : Nonempty Seed] (xor : ∀ x : X, x + x = 0)
  (τ : PMF Ω) (tab : Ω → (x : Q) → R x) (enc : K → X → Prog Q R X) (base : Seed → Prog Q R X) (one : X) (step : one ≠ 0)
  (plain : (∀ k x, NoDraw (enc k x)) ∧ ∀ s, NoDraw (base s))
attribute [instance] Setting.keys Setting.key Setting.blocks Setting.group Setting.seeds Setting.seed
namespace Setting
variable (C : Setting) {G : Type} {RG : G → Type}

/-- A public key is a seed and two blocks. -/
abbrev PK := C.Seed × C.X × C.X
/-- The oracles: those of the cipher, and the hash H(pk, x), whose answer is a pair of blocks. -/
abbrev Call := C.Q ⊕ C.PK × C.In
abbrev Ans : C.Call → Type := Two C.R fun _ => C.X × C.X
def world : Env C.Call C.Ans := beside (table C.τ C.tab) (.random fun _ => unif (C.X × C.X))
/-- The cipher under the key k. -/
def aes (k : C.K) (x : C.X) : Prog C.Call C.Ans C.X := left (C.enc k x)
/-- The two blocks of the public key, for the map P on blocks. up calls the oracles. -/
def pair (up : (x : C.Call) → Prog G RG (C.Ans x)) (P : C.X → Prog G RG C.X) (s : C.Seed) : Prog G RG (C.X × C.X) := do
  let c ← (left (C.base s)).via up; pure (← P c, ← P (c + C.one))
/-- The value P(a) + P(b), where (a, b) = H(pk, x). -/
def value (up : (x : C.Call) → Prog G RG (C.Ans x)) (P : C.X → Prog G RG C.X) (pk : C.PK) (x : C.In) : Prog G RG C.X := do
  let e ← up (.inr (pk, x)); pure ((← P e.1) + (← P e.2))
/-- One owner, who shows the public key and gives the value at each requested input. -/
@[reducible] def values : System C.Call C.Ans where
  Pub := C.PK
  σ := C.K
  Entry := C.In
  Out := C.X
  Act := Empty
  Ans _ := Unit
  start := do let k ← sample (unif C.K); let s ← sample (unif C.Seed); pure ((s, ← C.pair call (C.aes k) s), k)
  output pk x k := some <$> C.value call (C.aes k) pk x
  act _ a := a.elim
  done _ _ := true
  opens _ _ := False
/-- The number of blocks. -/
abbrev N : ℝ := Fintype.card C.X
/-- The calls below a reduction: the oracles, and the permutation under test. -/
abbrev Boxed : C.Call ⊕ C.X → Type := Two C.Ans fun _ => C.X
abbrev Below := Prog (C.Call ⊕ C.X) C.Boxed
def up (x : C.Call) : C.Below (C.Ans x) := call (R := C.Boxed) (.inl x)
def box (x : C.X) : C.Below C.X := call (R := C.Boxed) (.inr x)

/-! ## Theorem 4: listing the key or a value -/
/-- The attacker may also send guesses at values during the run, which get no answer. -/
abbrev Sys := C.values.guessing
/-- Its last word: guesses at the key, a chosen input, and guesses at the value there. -/
abbrev Word := List C.K × C.In × List C.X
/-- A guess sent before the first request for its input was right, as a later request shows. -/
def Early (l : C.Sys.Log) : Prop := ∃ x y l', ⟨.act (.inr (x, y)), ()⟩ :: l' <:+ l ∧ System.Fresh l' x ∧
  ⟨.output x, some y⟩ ∈ l
/-- **The listing game.** The list holds the key, or the value of the chosen input, which was not requested, or an early guess
was right. -/
def lists : C.Sys.Goal C.Word := fun w s => do
  let v ← C.value call (C.aes s.2.1) s.1 w.2.1
  pure (s.2.1 ∈ w.1 ∨ (System.Fresh s.2.2 w.2.1 ∧ v ∈ w.2.2) ∨ C.Early s.2.2)
/-- The distinguisher runs the game on its permutation. It accepts if a listed key fits the public key or a guess is right. -/
def lister : Code C.PK (Two C.Ans C.Sys.Reply) C.Word Unit C.Boxed Prop where
  σ := C.PK × C.Sys.Log
  first _ := do let s ← sample (unif C.Seed); let y ← C.pair C.up C.box s; pure ((s, y), (s, y), [])
  host
    | .inl x, s => (·, s) <$> C.up x
    | .inr (.output x), s => (fun v => (some v, s.1, ⟨.output x, some v⟩ :: s.2)) <$> C.value C.up C.box s.1 x
    | .inr (.act (.inr g)), s => pure ((), s.1, ⟨.act (.inr g), ()⟩ :: s.2)
    | .inr (.act (.inl a)), _ => a.elim
    | .inr (.peek p), _ => p.elim
  last w s := do
    let v ← C.value C.up C.box s.1 w.2.1
    let fits ← anyOf w.1 fun k => (· = s.1.2) <$> C.pair C.up (fun x => (C.aes k x).via C.up) s.1.1
    pure (fits ∨ (System.Fresh s.2 w.2.1 ∧ v ∈ w.2.2) ∨ C.Early s.2)
section Marks
variable {S : System C.Call C.Ans}
/-- Marks on an attacker's calls: hashes of inputs, calls of the cipher's oracles, requests for values, and acts. -/
def hashes : C.Call ⊕ S.Ask → Bool | .inl (.inr _) => true | _ => false
def ciphers : C.Call ⊕ S.Ask → Bool | .inl (.inl _) => true | _ => false
def requests : C.Call ⊕ S.Ask → Bool | .inr (.output _) => true | _ => false
def guesses : C.Call ⊕ S.Ask → Bool | .inr (.act _) => true | _ => false
end Marks
/-- The chance that m hashed pairs hold a cycle, with c and c + 1 merged, is at most this for 2 m (N + 2) < N². -/
def cycles (m : ℝ) : ℝ := let x := 2 * m * (C.N + 2) / C.N ^ 2; x / (2 * (1 - x))
/-- How much likelier a transcript on m points is under a permutation than under a function. -/
def ratio (m : ℕ) : ℝ := C.N ^ m / (Fintype.card C.X).descFactorial m
/-- At most h hashes of inputs, n requests, g guesses during the run and g' listed values. -/
structure Budget (A : C.Sys.Player C.Word) (h n g g' : ℕ) : Prop where
  (hash : ∀ pk, Law.Calls C.hashes (A pk) h) (ask : ∀ pk, Law.Calls C.requests (A pk) n)
  (guess : ∀ pk, Law.Calls C.guesses (A pk) g) (list : ∀ pk, Leaves (·.2.2.length ≤ g') (A pk))
end Setting
open Setting

/-- **Theorem 4** with free parameters. The list of keys may have any length. -/
def Listing : Prop := ∀ (C : Setting) (A : C.Sys.Player C.Word) h n g g', C.Budget A h n g g' →
  2 * n + 4 ≤ Fintype.card C.X → 2 * (h + n + 1 : ℝ) * (C.N + 2) < C.N ^ 2 →
  C.Sys.chance C.world C.lists A ≤ prp C.world C.aes (C.lister.run A ()) +
    C.cycles (h + n + 1) + C.ratio (2 * n + 4) * (g + g') / C.N + Fintype.card C.K / (C.N * (C.N - 1))
/-- **Theorem 4** for AES-128. The count q covers the hashes of the attacker, of the requests and of the chosen input.
The cost of the distinguisher, which grows with the list of keys, is in ListerCalls. -/
def Listing128 : Prop := ∀ (C : Setting) (A : C.Sys.Player C.Word) h n g g' (q : ℕ), C.Budget A h n g g' →
  Fintype.card C.X = 2 ^ 128 → Fintype.card C.K = 2 ^ 128 → n ≤ 2 ^ 64 → h + n + 1 ≤ q → g + g' ≤ q → q ≤ 2 ^ 126 →
  C.Sys.chance C.world C.lists A ≤ prp C.world C.aes (C.lister.run A ()) + 10 * q / 2 ^ 128
/-- The distinguisher's calls: 2 n + 4 of the permutation, h + n + 1 hashes of inputs, and, for m listed keys, 2 m runs of
the cipher and m + 1 hashes of the seed, each of at most j calls, beside the attacker's u. -/
def ListerCalls : Prop := ∀ (C : Setting) (A : C.Sys.Player C.Word) h n u m j, (∀ pk, Law.Calls C.hashes (A pk) h) →
  (∀ pk, Law.Calls C.requests (A pk) n) → (∀ pk, Law.Calls C.ciphers (A pk) u) → (∀ pk, Leaves (·.1.length ≤ m) (A pk)) →
  (∀ k x, Law.Calls (fun _ => true) (C.enc k x) j) → (∀ s, Law.Calls (fun _ => true) (C.base s) j) →
  Law.Calls Sum.isRight (C.lister.run A ()) (2 * n + 4) ∧
    Law.Calls (onBelow Sum.isRight) (C.lister.run A ()) (h + n + 1) ∧
    Law.Calls (onBelow Sum.isLeft) (C.lister.run A ()) (u + (3 * m + 1) * j)

/-! ## The quantum bound: pseudorandom values against quantum queries -/
namespace Setting
variable (C : Setting)
/-- The simulator shows a uniform seed with two uniform blocks and passes oracle calls on. -/
def sim : C.values.Sim where
  τ := Unit
  Z := Empty
  V _ := Unit
  ν _ := .pure ()
  start := (·, ()) <$> sample (unif C.PK)
  oracle x _ := (·, ()) <$> call (R := Two (Two C.Ans fun _ : Empty => Unit) fun _ : C.In => Option C.X) (.inl (.inl x))
  defined _ _ := pure true
  agrees a := a.elim
  act a := a.elim
  keeps a := a.elim
/-- The distinguisher runs the real game on its permutation. -/
def teller : Code C.PK (Two C.Ans C.values.Reply) Prop Unit C.Boxed Prop where
  σ := C.PK
  first _ := do let s ← sample (unif C.Seed); let y ← C.pair C.up C.box s; pure ((s, y), (s, y))
  host
    | .inl x, s => (·, s) <$> C.up x
    | .inr (.output x), s => (fun v => (some v, s)) <$> C.value C.up C.box s x
    | .inr (.act a), _ => a.elim
    | .inr (.peek p), _ => p.elim
  last a _ := pure a
/-- Trees of t hashed pairs at work W. -/
def trees (t : ℕ) (W : ℝ) : ℝ := C.N * (8 * W / C.N) ^ t
/-- Sums over a forest with n + 1 edges and at most 2 t blocks in a component: forced collisions, and the share of
permutations that is missing. -/
def forest (t n : ℕ) : ℝ := t * (n + 1) / C.N + t * (n + 1) * ((2 * n + 2) / C.N) ^ 2 / (1 - 2 * t * (2 * n + 2) / C.N)
/-- A quantum attacker plays A with q queries in d layers, to any oracle, h classical hashes of inputs, and n requests. -/
structure Meets (A : C.values.Player Prop) (q d h n : ℕ) : Prop where
  (counted : ∀ pk, Qrom.Counted C.values.mark C.hashes 1 q d h (A pk)) (ask : ∀ pk, Law.Calls C.requests (A pk) n)
end Setting

/-- **The quantum bound** with free parameters. The work counts the hash of each request and of the seed. -/
def Pseudorandom : Prop := ∀ (C : Setting) (A : C.values.Player Prop) q d h n t, C.Meets A q d h n → 1 ≤ t →
  let W := work q d (h + n + 1); 2 * t * (2 * n + 2) < Fintype.card C.X → 2 * W * (C.N + 2) < C.N ^ 2 →
  C.sim.delta C.world (fun _ => unif C.X) A ≤ |prp C.world C.aes (C.teller.run A ())| + C.cycles W + C.trees t W + C.forest t n
/-- **The quantum bound** for blocks of 128 bits. -/
def Pseudorandom128 : Prop := ∀ (C : Setting) (A : C.values.Player Prop) q d h n, C.Meets A q d h n →
  Fintype.card C.X = 2 ^ 128 → n ≤ 2 ^ 64 → let W := work q d (h + n + 1); W ≤ 2 ^ 128 / 16 →
  C.sim.delta C.world (fun _ => unif C.X) A ≤ |prp C.world C.aes (C.teller.run A ())| + 3 * W / 2 ^ 128 + 1 / 2 ^ 54
/-- A shadow meets the counts, and the ideal game answers queries in superposition. The distinguisher is a circuit with the
attacker's queries and layers, which reach the oracles alone, and it calls the permutation classically, 2 n + 2 times. Here c
counts all classical oracle calls of the attacker, and j those of the hash of a seed. -/
def TellerLifts : Prop := ∀ (C : Setting) (A : Attacker C.PK (C.Call ⊕ C.values.Ask) (Two C.Ans C.values.Reply) Prop) q d c n j,
  A.Caps Sum.isLeft 1 q d c → (∀ pk, Law.Calls C.requests (A.shadow pk) n) → (∀ s, Law.Calls (fun _ => true) (C.base s) j) →
  C.Meets A.shadow q d c n ∧ C.sim.Still (fun _ => unif C.X) 1 ∧
    Lifts (fun p => C.teller.run p) A Sum.isLeft (Law.Plain Sum.isLeft · 1) q d (j + n + c) ∧
    Law.Calls Sum.isRight (C.teller.run A.shadow ()) (2 * n + 2)
end Vrf.Symmetric.AesSum
