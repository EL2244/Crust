import Vrf.Vole.Statement.Cipher
/-! # The AES trees hide

Theorem C of designs/d-symmetric/proofs.md, section 11, against classical queries. The page counts the honest calls of the
ciphers as queries, and takes each salt to be fresh when its proof is made. Here both are steps of a named adversary: `wary B`
runs the verifier on each proof that B gets, and accepts if B hashed a statement into its salt before it got the proof. -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Fintype Nizk
variable (P : Params)

/-- The system for all strings that meet the constraints. A statement has one proof, and the secret is δ. -/
def system (t : ℕ) := (ops P).system (faker P) (Outer.fixed P.R ((), fun _ _ => ())) True t
/-- The AES-128 keys of one proof. -/
def keys : ℕ := ∑ i, (P.G.n i + blocks P i + 1) + 2 * card P.G.E
/-- A bound on the calls of the verifier. -/
def nvHide : ℕ := ∑ i, 2 ^ (P.G.n i + 2) * (blocks P i + 2) + 4 * card P.G.E + 4 * (128 + P.tl + P.dm + P.nq) + P.nh +
  keys P + 16

section Wary
variable {P} {G : Type} {RG : G → Type}
abbrev Adv (P : Params) (RG : G → Type) := Asker RG (V P) P.St (Bits P.S.Wit) (Proof (ops P))
def salted : Z P → List P.St | .inl (.salt s) => [s] | _ => []
/-- The state lists the statements that were hashed into salts and those that were proved. Its last part says that a statement
was hashed before its first proof. -/
def waryHost : (c : Ask G (Z P) P.St (Bits P.S.Wit)) → List P.St × List P.St × Prop →
    Adv P RG (c.Reply RG (V P) (Proof (ops P)) × List P.St × List P.St × Prop)
  | .other g, u => (·, u) <$> call (Ask.other g)
  | .hash z, u => (·, salted z ++ u.1, u.2) <$> call (Ask.hash z)
  | .prove s w, u => do
    let some π ← call (R := Ask.Reply RG (V P) (Proof (ops P))) (Ask.prove s w) | pure (none, u)
    let _ ← ((ops P).verify s π).via fun z => call (Ask.hash z)
    pure (some π, u.1, s :: u.2.1, u.2.2 ∨ s ∈ u.1 ∧ s ∉ u.2.1)
def wary (B : Adv P RG Prop) : Adv P RG Prop := (fun r => r.1 ∨ r.2.2.2) <$> B.serve waryHost ([], [], False)
end Wary

/-- More than ν of the keys of n proofs are equal. -/
def crowd (ν n : ℕ) : ℝ := n.choose (ν + 1) * keys P ^ (ν + 1) / (2 ^ 128) ^ ν
/-- With N calls in all: more than ν equal keys; no counter serves; two equal blocks among a proof's coins; a call that meets the
hidden answer at a leaf or a label, or two hidden entries that meet; and a call that meets a salt, a digest or the key of the coins. -/
def hideErr (ν q n : ℕ) : ℝ := let N : ℝ := q + 3 * n * nvHide P
  crowd P ν n + n * (faker P).stuck + n * 148 ^ 2 / 2 ^ 129 + ν * (N + 3 * n * keys P) / 2 ^ 128 + 12 * n * N / 2 ^ 256
/-- **Theorem C.** Beside any other oracles, the real chance that B accepts is at most the simulated chance that B accepts, a
salt was not fresh, or one of the 2ν guesses of a query by B or by the verifier is δ, plus the error. -/
def Hides : Prop := ∀ (P : Params) (ν : ℕ), Finite P.St → Finite P.Y → Finite P.Lane → P.Ok →
  P.G.Exact → P.R.Graded (P.dm + 1) → 0 < ν →
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : Adv P RG Prop) (q n : ℕ), B.Fits q n →
    (system P (2 * ν)).slack (Core.beside E (ideal P)) (wary B) ≤ hideErr P ν q n
/-- The keys of a proof's leaves and labels. -/
abbrev Ends := (Σ i, Fin (blocks P i + 1)) ⊕ P.G.E × Fin 2
/-- The same simulator, which also draws a uniform string for each such key. A query under the key makes a second guess: its
output plus that string. So each hidden entry costs two guesses, as at an inner node. -/
def padded : Faker (ops P) :=
  { faker P with
    Note := (faker P).Note × (Ends P → Blk)
    note σ π := do pure (← (faker P).note σ π, ← sample (unif _))
    guess σ π a z := (faker P).guess σ π a.1 z ++ match z with
      | ⟨.inr (.inl (k, fwd, x)), y⟩ => Finset.univ.toList.flatMap fun j =>
          if Sum.elim (fun p => a.1.2.2.1 p.1 p.2) a.1.2.2.2 j = k then [(if fwd then y else x : Blk) + a.2 j] else []
      | _ => [] }
def system₂ (t : ℕ) := (ops P).system (padded P) (Outer.fixed P.R ((), fun _ _ => ())) True t
def hideErr₂ (ν q n : ℕ) : ℝ := let N : ℝ := q + 3 * n * nvHide P
  crowd P ν n + n * (faker P).stuck + n * 148 ^ 2 / 2 ^ 129 + 3 * ν * n * keys P / 2 ^ 128 + (ν * N / 2 ^ 128) ^ 2 + 12 * n * N / 2 ^ 256
/-- **Theorem C, with the guesses at uniform strings among the 2ν.** No term that is linear in q over 2^128 is left. -/
def Hides₂ : Prop := ∀ (P : Params) (ν : ℕ), Finite P.St → Finite P.Y → Finite P.Lane → P.Ok →
  P.G.Exact → P.R.Graded (P.dm + 1) → 0 < ν →
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : Adv P RG Prop) (q n : ℕ), B.Fits q n →
    (system₂ P (2 * ν)).slack (Core.beside E (ideal P)) (wary B) ≤ hideErr₂ P ν q n
/-- The wrapper only adds acceptance to the real run, and makes n nv more queries. -/
def WaryFits : Prop := ∀ (P : Params) (t : ℕ) (G : Type) (RG : G → Type) (B : Adv P RG Prop),
  (∀ q n, B.Fits q n → (wary B).Fits (q + n * nvHide P) n) ∧
  ∀ E : Env G RG, (Core.beside E (ideal P)).Pr ((system P t).real B) ≤ (Core.beside E (ideal P)).Pr ((system P t).real (wary B))
/-- No counter serves with a chance that falls with the number of counters. -/
def Stuck : Prop := ∀ P : Params, P.thr ≤ 2 ^ 64 → 0 < P.thr →
  (faker P).stuck ≤ (1 - (P.thr / 2 ^ 64 - 1 / 2 ^ 96) * (1 - 1 / card P.G.Chal)) ^ 2 ^ 32
/-- The page's numbers: 2^64 proofs with at most 2^10 keys each, and ν = 2. -/
def CrowdFigure : Prop := ∀ P : Params, keys P ≤ 2 ^ 10 → crowd P 2 (2 ^ 64) ≤ 2 ^ (-36 : ℝ)
end Vrf.Vole.Cipher
