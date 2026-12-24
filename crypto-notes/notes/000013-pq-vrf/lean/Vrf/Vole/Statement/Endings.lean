import Vrf.Vole.Statement.Explain
import Vrf.Vole.Statement.Direct
import Vrf.Vole.Statement.Numbers
import Vrf.Vole.Statement.Rounds
import Vrf.Vole.Statement.Complete
/-! # How the chain of digests ends in the references

At degree 2, lean.py and lean.c make no third hash. ref.py takes the ground bits and Δ from one hash, and accepts Δ = 0.
Two further endings take them from one hash and refuse Δ = 0, with a third hash and without. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype

namespace Ops
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V)
/-- The verifier with no test of Δ ≠ 0. -/
def verifyAll (s : R.St) (π : Proof O) : Prog Z V Bool := do
  let σ ← O.salt s π.sent
  let some (f, q) ← O.recover σ π | pure false
  let h ← O.C.replay s σ f q π.later
  pure (decide ((← O.C.last h π.later.ctr) = some π.later.c))
/-- The first counter from the list that gives a challenge with a short opening. -/
def searchAll (h : O.C.D) (reveal : S.Chal → Prog Z V (Option O.T.Open)) :
    List (Fin O.C.counters) → Prog Z V (Option (Fin O.C.counters × S.Chal × O.T.Open))
  | [] => pure none
  | i :: l => do
    let some c ← O.C.last h i | searchAll h reveal l
    let some o ← reveal c | searchAll h reveal l
    pure (some (i, c, o))
def proveAll (x : R.St × R.Say) (w : Bits S.Wit) : Prog Z V (Option (Proof O)) := do
  let sent ← O.nonce; let σ ← O.salt x.1 sent; let k ← O.coins x.1 σ w
  let r ← O.upto x w σ (← O.T.grow σ k.1 (w ∘ .inl)) k.2
  Option.map (fun y => r.2 y.2.1 sent y.1 y.2.2) <$> O.searchAll r.1 (O.T.reveal σ k.1 (w ∘ .inl)) (List.finRange _)
end Ops

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
variable (X) in
/-- The ending of Statement/Modes.lean, the one with no third hash, and the one in which e cuts a hash below num into a spare
value and Δ. In ref.py num is 2^128, den is 2^(128 + g), and Δ is the low b bits. `joint` cuts one hash in the same way and
refuses Δ = 0, and `least` does so with no third hash. -/
inductive Ending
  | plain | two | one (k : ℕ) (e : Fin X.num ≃ Fin k × S.Chal)
  | joint (k : ℕ) (e : Fin X.num ≃ Fin k × S.Chal) | least (k : ℕ) (e : Fin X.num ≃ Fin k × S.Chal)
namespace Ending
variable (μ : Ending X)
/-- The challenge of a counter that passes, from the answers at its two points. With one hash the second point is not read. -/
def chal (y : Fin X.den × S.Chal) : S.Chal :=
  match μ with | one _ e | joint _ e | least _ e => if h : y.1.val < X.num then (e ⟨y.1, h⟩).2 else 0 | _ => y.2
variable (R) in
def chain : X.Chain R :=
  { digests R X with
    chi h := match μ with | two | least .. => pure 0 | _ => at' (.chi h)
    third h a a0 := match μ with | two | least .. => pure h | _ => at' (.third h a a0)
    last h i := match μ with
      | plain | two => lastCall h i
      | _ => (fun y : Fin X.den => if y.val < X.num then some (μ.chal (y, 0)) else none) <$> at' (.grind h i) }
/-- The challenges that the verifier takes. -/
def takes (c : S.Chal) : Prop := match μ with | one .. => True | _ => c ≠ 0
variable (R) in
/-- With no third hash there is no degree check. At Δ = 0 the field is larger than twice the degree. -/
def Ok : Prop := match μ with
  | plain | joint .. => True | two | least .. => IsEmpty R.NH ∧ S.dm = 0 | one .. => 2 * max 2 (S.dm + 1) < card S.K
/-- The counter passes, and gives a challenge that the verifier takes and that has an opening. -/
def Valid (short : S.Chal → Prop) (y : Fin X.den × S.Chal) : Prop := y.1.val < X.num ∧ μ.takes (μ.chal y) ∧ short (μ.chal y)
/-- The simulator takes the first valid counter of its plan. `old` does so where Δ has a hash of its own. -/
def found (short : S.Chal → Prop) (old : (Fin X.counters → Fin X.den × S.Chal) → Option (Fin X.counters × S.Chal))
    (p : Fin X.counters → Fin X.den × S.Chal) : Option (Fin X.counters × S.Chal) := match μ with
  | plain | two => old p
  | _ => ((List.finRange _).find? fun i => decide (μ.Valid short (p i))).map fun i => (i, μ.chal (p i))
variable {Z : Type} {V : Z → Type} (O : Ops R Z V)
def prove := match μ with | one .. => O.proveAll | _ => O.prove
def verify := match μ with | one .. => O.verifyAll | _ => O.verify
def system (F : Faker O) {St W K : Type} (U : Outer R St W K) (once : Prop) (t : ℕ) : Nizk.System U.rel V (Proof O) K :=
  { O.system F U once t with
    prove s w := do let y ← sample (U.wit s w); μ.prove O (U.st s, y.2) y.1
    verify s π := if U.fits s π.later.m1 then μ.verify O (U.st s) π else pure false }
end Ending

variable {St W K : Type}
abbrev LeanForm.opsAt (F : LeanForm) (μ : Ending F.X) := leanOps F.G F.z (μ.chain (S := F.S) F.R) F.sa F.co
def LeanForm.fakerAt (F : LeanForm) (μ : Ending F.X) : Faker (F.opsAt μ) :=
  let A := leanFaker F.G F.z (μ.chain (S := F.S) F.R) id rfl F.sa F.co
  { A with found := μ.found (fun _ => True) A.found }
/-- With the ending `two`, a hashed salt and derived coins, this is lean.py at degree 2. -/
def LeanForm.systemAt (F : LeanForm) (μ : Ending F.X) (U : Outer (S := F.S) F.R St W K) :=
  μ.system (F.opsAt μ) (F.fakerAt μ) U F.co.once F.t
abbrev Whole.opsAt (F : Whole) (μ : Ending F.X) := wholeOps F.G F.z F.tree F.cap (μ.chain (S := F.S) F.R) F.sa F.co
def Whole.fakerAt (F : Whole) (μ : Ending F.X) : Faker (F.opsAt μ) :=
  let A := wholeFaker F.G F.z F.tree F.cap (μ.chain (S := F.S) F.R) id rfl F.sa F.co
  { A with found := μ.found (Fits F.G F.tree F.cap) A.found }
/-- With the ending `one` this has the challenges of ref.py, whose proof also holds the spare value. -/
def Whole.systemAt (F : Whole) (μ : Ending F.X) (U : Outer (S := F.S) F.R St W K) :=
  μ.system (F.opsAt μ) (F.fakerAt μ) U F.co.once F.t

/-- The plain ending gives the systems of Statement/Claims.lean. -/
def EndPlain : Prop := (∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K), F.systemAt .plain U = F.system U) ∧
  ∀ (F : Whole) (St W K : Type) (U : Outer (S := F.S) F.R St W K), F.systemAt .plain U = F.system U
/-- Counts of calls and guesses. -/
def EndLawful : Prop :=
  (∀ (F : LeanForm) μ (St W K : Type) (U : Outer (S := F.S) F.R St W K),
    (F.systemAt μ U).Lawful F.t (np F.S F.R F.z) (nv F.S F.R) (nv F.S F.R)) ∧
  ∀ (F : Whole) μ (St W K : Type) (U : Outer (S := F.S) F.R St W K),
    (F.systemAt μ U).Lawful F.t (np F.S F.R F.z) (nv F.S F.R) (nv F.S F.R)
/-- **Theorem 1** for each ending, with the same bound. -/
def WholeEndExtracts : Prop := ∀ (F : Whole) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ)
  (D : F.R.Doom ε), μ.Ok (S := F.S) F.R → Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.systemAt μ U).Extracts Pt.law fun q n m =>
    let N : ℝ := q + (n + m) * nv F.S F.R; N * roundErr F.S F.z (card F.G.Chal) ε + 7 * N ^ 2 / M
def LeanEndExtracts : Prop := ∀ (F : LeanForm) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ)
  (D : F.R.Doom ε), μ.Ok (S := F.S) F.R → Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.systemAt μ U).Extracts Pt.law fun q n m =>
    let N : ℝ := q + (n + m) * nv F.S F.R; N * roundErr F.S F.z (card F.G.Chal) ε + 7 * N ^ 2 / M
/-- **Theorem 2** for each ending. -/
def LeanEndSound : Prop := ∀ (F : LeanForm) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ)
  (D : F.R.Doom ε) (x : Fin F.G.τ → ℕ), μ.Ok (S := F.S) F.R → Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → U.Dooms D →
  U.Carries → card F.Head = 128 → 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) →
  (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) → 0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D →
  (F.systemAt μ U).SimSound Pt.law fun q n m => let N : ℝ := q + (n + m) * nv F.S F.R
    N * (roundErr F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε + 1.02 / 2 ^ 134) + 7 * N ^ 2 / M
/-- **Completeness** for each ending. -/
def LeanEndComplete : Prop := ∀ (F : LeanForm) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K),
  μ.Ok (S := F.S) F.R → F.G.Exact → F.R.Graded (F.dm + 1) → U.Honest → U.Carries →
  (F.systemAt μ U).Complete Pt.law (stall F.z (portion (μ.Valid fun _ => True)))
def WholeEndComplete : Prop := ∀ (F : Whole) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K),
  μ.Ok (S := F.S) F.R → F.G.Exact → F.R.Graded (F.dm + 1) → U.Honest → U.Carries →
  (F.systemAt μ U).Complete Pt.law (stall F.z (portion (μ.Valid (Fits F.G F.tree F.cap))))
/-- The share of valid counters. With one hash the challenge zero counts. -/
def EndValid : Prop := ∀ (S : Shape) (X : Space (S := S)) (μ : Ending X) (short : S.Chal → Prop), X.num ≤ X.den →
  portion (μ.Valid short) = X.num / X.den * portion fun c => μ.takes c ∧ short c
/-- The simulators give up with the chance that all counters of one digest fail. -/
def EndStuck : Prop := (∀ (F : LeanForm) μ, (F.fakerAt μ).stuck = (1 - portion (μ.Valid fun _ => True)) ^ F.z.counters) ∧
  ∀ (F : Whole) μ, (F.fakerAt μ).stuck = (1 - portion (μ.Valid (Fits F.G F.tree F.cap))) ^ F.z.counters
/-- **Theorem 3** for each ending. -/
def LeanEndHides : Prop := ∀ (F : LeanForm) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) x a (M : ℝ),
  μ.Ok (S := F.S) F.R → U.Direct x a → F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
  0 < M → Apart F.sa F.co (2 ^ card F.Head) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ →
  (F.systemAt μ U).Hides Pt.law fun q n =>
    let N : ℝ := q + 2 * n * nv F.S F.R; shared F.co n F.t + n * (F.fakerAt μ).stuck + 4 * N ^ 2 / M
def WholeEndHides : Prop := ∀ (F : Whole) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) x a (M : ℝ),
  μ.Ok (S := F.S) F.R → U.Direct x a → F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
  0 < M → Apart F.sa F.co (min (2 ^ card F.Tail) (card F.Seed)) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ →
  (F.systemAt μ U).Hides Pt.law fun q n => let N : ℝ := q + 2 * n * nv F.S F.R
    F.t * q / card F.Seed + shared F.co n F.t + n * (F.fakerAt μ).stuck + 4 * N ^ 2 / M
/-- With derived coins and a short hashed salt, as in ref.py. -/
def WholeEndHidesShort : Prop := ∀ (F : Whole) (μ : Ending F.X) (St W K : Type) (U : Outer (S := F.S) F.R St W K) x a (M : ℝ) r,
  μ.Ok (S := F.S) F.R → U.Direct x a → F.G.Exact → F.R.Graded (F.dm + 1) → F.co = .derived r → F.sa = .hashed → F.z.binds →
  0 < F.t → 0 < M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ →
  (F.systemAt μ U).Hides Pt.law fun q n => let N : ℝ := q + 2 * n * nv F.S F.R
    3 * F.t * N / min (2 ^ card F.Tail) (card F.Seed : ℝ) + (q + n).choose (F.t + 1) / card F.z.Salt ^ F.t +
      n * (F.fakerAt μ).stuck + 4 * N ^ 2 / M
end Vrf.Vole
