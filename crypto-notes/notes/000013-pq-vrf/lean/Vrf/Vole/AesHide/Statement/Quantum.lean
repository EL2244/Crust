import Vrf.Vole.AesHide.Statement.Cells
import Vrf.Vole.Statement.QuantumHide
/-! # The AES trees against quantum queries: the simulator with tests

The form of Statement/QuantumHide.lean. At each request the simulator draws the proof's digests, answers the points that start
with them from new tables, and plants the hidden entries in the ciphers. It cannot name these entries, so it computes the
planted ciphers by tests on the offset. The answer at a hidden leaf or label depends on the whole witness and on a uniform pad,
and needs a check of its own.

The chain makes its third hash, as lean.c does above degree 2 and the crate does at its sets. The form of lean.c at degree 2
(opsTwo, Statement/CipherTwo.lean) has no statement here. -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Finset Function
variable {P : Params} {G α : Type} {RG : G → Type}

/-- The calls of QuantumHide.lean, and a check (s, f, y), which gives the witness w of s if f w = y. -/
abbrev Probes (P : Params) (G : Type) := Probe G (Z P) P.R.St (Bits P.S.Label) ⊕ P.St × (Bits P.S.Wit → Blk) × Blk
abbrev Replies (P : Params) (RG : G → Type) : Probes P G → Type :=
  Two (Probe.Reply P.R RG (V P)) fun _ => Option (Bits P.S.Wit)
abbrev Sim (P : Params) (RG : G → Type) := Prog (Probes P G) (Replies P RG)
def replies (wit : Wits (S := P.S) P.R RG) : (c : Probes P G) → World RG (V P) (Replies P RG c)
  | .inl c => wit.answer c
  | .inr c => (·.bind fun x => if c.2.1 x.1 = c.2.2 then some x.1 else none) <$> Core.left (wit c.1)
def plainly (z : Z P) : Sim P RG (V P z) := call (R := Replies P RG) (.inl (.hash z))
/-- A test (s, δ) or a check (s, f, y). -/
abbrev Trial (P : Params) := (P.St × Blk) ⊕ P.St × (Bits P.S.Wit → Blk) × Blk
/-- If the trial passes, its witness goes to yes. -/
def trying {β : Type} (t : Trial P) (yes : Bits P.S.Wit → Sim P RG β) (no : Sim P RG β) : Sim P RG β := match t with
  | .inl g => do (← call (R := Replies P RG) (.inl (.test g.1 g.2))).elim no yes
  | .inr g => do (← call (R := Replies P RG) (.inr g)).elim no yes

/-- The salt and the three digests of the chain. -/
abbrev Links := Dg × Dg × Dg × Dg
/-- The digest that answers a call for a salt or a link. -/
def Links.at (D : Links) : (z : Z P) → Option (V P z)
  | .inl (.salt _) => some D.1 | .inl (.first ..) => some D.2.1 | .inl (.second ..) => some D.2.2.1
  | .inl (.third ..) => some D.2.2.2 | _ => none
/-- The points that start with the digest before them, and AES-256 under the salt and under the last digest. -/
def Links.Starts (D : Links) : Z P → Prop
  | .inl (.coins σ _) => σ = D.1 | .inl (.first σ ..) => σ = D.1 | .inl (.second h ..) => h = D.2.1
  | .inl (.third h ..) => h = D.2.2.1 | .inl (.delta h _) => h = D.2.2.2 | .inr (.inr x) => x.1 = D.1 ∨ x.1 = D.2.2.2
  | _ => False
def halves (a b : Blk) : Dg := fun i => if h : i.val < 128 then a ⟨i, h⟩ else b ⟨i - 128, by omega⟩
/-- The simulator's draws: digests, new tables, blocks for the hidden entries, and the halves of the key of the coins. -/
structure Lot (P : Params) where (D : Links) (B : Ω P) (r : Rest P) (tag pad : Blk)
/-- A proof made with no witness, with its draws and the calls that made it. -/
structure Kept (P : Params) extends Lot P where (m : Made P) (log : Log (V P))
namespace Kept
variable (y : Kept P) (w : Bits P.S.Wit)
def told : Made P := { y.m with w }
def blocks : Rest P := fill (y.told w).unseen y.r
def ans : Slot P → Blk := (y.told w).ans (y.blocks w)
def κ (δ : Blk) : Dg := halves y.tag (y.pad + δ)
/-- AES-256 under the key K of the coins: the new permutation with the coins written in. -/
def coins (K : Dg) : Equiv.Perm Blk := univ.toList.foldr (init := y.B.2.2 K) fun j π =>
  Equiv.swap (π (num (caddr P j))) ((y.told w).coin (y.blocks w) j) * π
/-- The trial that passes if x is the hidden argument, and the one that passes if x is the hidden answer. -/
def isArg (j : Slot P) (x : Blk) : Trial P := .inl (y.m.s, x + (y.told 0).arg j)
def isAns : Slot P → Blk → Trial P
  | .inl p, x => .inl (y.m.s, invFun (fun s => orth s + (part y.m.c p.1 p.2.succ + 1) • s) (x + (y.told 0).node p))
  | j, x => .inr (y.m.s, (y.ans · j), x)
/-- The answers that need no witness: the digests at the points that the proof hashed, and the new tables. -/
def shown (z : Z P) : Option (V P z) :=
  (if ∃ e ∈ y.log, e.1 = z then y.D.at z else none).or (if y.D.Starts z then some (tab y.B z) else none)
end Kept
/-- The statements that were requested, the newest first, each with its new salt and its proof. -/
abbrev Shelf (P : Params) := List (P.St × Dg × Option (Kept P))
/-- The answer to a query. Each proof changes the answers of the proofs before it. A query follows at most ν proofs that have
its key of AES-128, or the tag of its key of AES-256. -/
def answer : ℕ → Shelf P → (z : Z P) → Sim P RG (V P z)
  | _, [], z => plainly z
  | ν, (s, σ, none) :: l, z => match z with
    | .inl (.salt s') => if s' = s then pure σ else answer ν l (.inl (.salt s'))
    | z => answer ν l z
  | ν, (_, _, some y) :: l, z =>
    let rest (ν : ℕ) (z : Z P) : Sim P RG (V P z) := (y.shown z).elim (answer ν l z) pure
    match z with
    | .inl (.coins σ δ) => if σ = y.D.1 then trying (.inl (y.m.s, δ)) (fun _ => pure (y.κ δ)) (rest ν _) else rest ν _
    | .inl z => rest ν (.inl z)
    | .inr (.inr (K, x)) => if h : ∃ δ, K = y.κ δ then (match ν with
        | 0 => plainly _
        | ν + 1 => trying (.inl (y.m.s, h.choose)) (fun w => pure (Core.both (y.coins w K) x)) (rest ν _)) else rest ν _
    | .inr (.inl (k, fwd, x)) => if h : ∃ j, y.m.key j = k then (match ν with
        | 0 => plainly _
        | ν + 1 =>
          let j := h.choose; let E (x : Blk) : Sim P RG Blk := answer ν l (.inr (.inl (k, fwd, x)))
          if fwd then trying (y.isArg j x) (fun w => pure (y.ans w j)) do
            let v ← E x; trying (y.isAns j v) (fun w => E ((y.told w).arg j)) (pure v)
          else trying (y.isAns j x) (fun w => pure ((y.told w).arg j)) do
            let v ← E x; trying (y.isArg j v) (fun w => E (y.ans w j)) (pure v)) else answer ν l _
/-- The permutation and the challenges under the last digest. -/
def Lot.plan (t : Lot P) : Plan P := (t.B.2.2 t.D.2.2.2, fun i => t.B.1 (.delta t.D.2.2.2 i))
variable [Fintype (Pt P)] (ν : ℕ)
def lots (σ : Dg) : PMF (Lot P) := (unif (Dg × Dg × Dg)).bind fun D => (unif (Ω P)).bind fun B =>
  (unif (Rest P)).bind fun r => (unif (Blk × Blk)).map fun x => ⟨(σ, D), B, r, x.1, x.2⟩
/-- The simulator of Theorem C, which reads the drawn digests, the new tables and its own answers. -/
def keep (l : Shelf P) (s : P.St) (σ : Dg) : Sim P RG (Option (Kept P)) := do
  let t ← sample (lots σ); let x ← sample (unif (Open P × P.S.Draws))
  ((faker P).found t.plan).elim (pure none) fun y => (fun r => some ⟨t, r.1, r.2⟩) <$>
    (record (rest s 0 (t.plan, x) y.1 y.2) []).via fun z =>
      ((t.D.at z).or (if t.D.Starts z then some (tab t.B z) else none)).elim (answer ν l z) pure
def simHost : (c : Ask G (Z P) P.St Unit) → Shelf P → Sim P RG (c.Reply RG (V P) (Proof (ops P)) × Shelf P)
  | .other g, l => (·, l) <$> call (R := Replies P RG) (.inl (.other g))
  | .hash z, l => (·, l) <$> answer ν l z
  | .prove s _, l => match l.find? fun y => decide (y.1 = s) with
    | some y => pure (y.2.2.map (·.m.π), l)
    | none => do
      let σ ← sample (unif Dg)
      let y ← (← call (R := Replies P RG) (.inl (.said s))).elim (pure none) fun _ => keep ν l s σ
      pure (y.map (·.m.π), (s, σ, y) :: l)
/-- **The simulator.** -/
def simulate (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) : Sim P RG α := Prod.fst <$> p.serve (simHost ν) []

omit [Fintype (Pt P)] in
/-- The salt of a statement comes from another table T until its proof is requested. -/
def veil (T : P.St → Dg) (L : List P.St) : (z : Z P) → Asker RG (V P) P.St Unit (Proof (ops P)) (V P z)
  | .inl (.salt s) => if s ∈ L then call (Ask.hash (Sum.inl (Pt.salt s) : Z P)) else pure (T s)
  | z => call (Ask.hash z)
omit [Fintype (Pt P)] in
def veilHost (T : P.St → Dg) : (c : Ask G (Z P) P.St Unit) → List P.St →
    Asker RG (V P) P.St Unit (Proof (ops P)) (c.Reply RG (V P) (Proof (ops P)) × List P.St)
  | .hash z, L => (·, L) <$> veil T L z
  | .prove s w, L => (·, s :: L) <$> call (Ask.prove s w)
  | .other g, L => (·, L) <$> call (Ask.other g)
omit [Fintype (Pt P)] in
def veiled [Fintype P.St] (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) : Asker RG (V P) P.St Unit (Proof (ops P)) α := do
  let T ← sample (unif (P.St → Dg))
  Prod.fst <$> p.serve (veilHost T) []

/-- The marks of tests and checks, of calls of the plain oracles, of calls of the side world, and of all calls that may be made in
superposition. -/
def onTrial (c : Probes P G) : Bool := c matches .inl (.test ..) || c.isRight
def onPlain (c : Probes P G) : Bool := c matches .inl (.hash _)
def onSide (c : Probes P G) : Bool := c matches .inl (.other _)
def onOracle (c : Probes P G) : Bool := !(c matches .inl (.said _))
/-- The simulator lifts. A query costs at most 2^(ν + 1) - 2 tests or checks and 2^ν calls of the plain oracles, and a request
costs as much as 2 nvHide classical queries. The calls of the side world are the player's own. -/
def Tests : Prop := ∀ (P : Params) [Fintype (Pt P)] (G α : Type) (RG : G → Type) [∀ g, Nonempty (RG g)] (ν : ℕ), 0 < ν →
  (∀ l z, Qrom.Reads onOracle onTrial (answer (P := P) (RG := RG) ν l z) (2 ^ (ν + 1) - 2) ∧
    Qrom.Reads onOracle onPlain (answer (P := P) (RG := RG) ν l z) (2 ^ ν)) ∧
  ∀ (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) (j q d h n : ℕ), Plays j q d h n p → let h' := h + n * (2 * nvHide P)
    Qrom.Counted onOracle onTrial (j * (2 ^ (ν + 1) - 2)) q d ((2 ^ (ν + 1) - 2) * h') (simulate ν p) ∧
    Qrom.Counted onOracle onPlain (j * 2 ^ ν) q d (2 ^ ν * h') (simulate ν p) ∧
    Law.Calls (· matches .inl (.said _)) (simulate ν p) n ∧
    ∀ g, Qrom.Counted (fun c => !(c matches .prove ..)) (· matches .other _) j q d g p → Qrom.Counted onOracle onSide j q d g (simulate ν p)
/-- A bound on the calls of the prover, with all 2^32 counters, and of the steps between it and the simulator. -/
def npHide (P : Params) : ℕ := 2 ^ 36 + 16 * nvHide P
/-- Five digests and each hidden entry are new when their proof is made; more than ν equal keys or tags; no counter serves;
two equal blocks among a proof's coins; a call of the verifier meets a hidden entry of its proof; two equal digests. -/
def quantumErr (P : Params) (ν n : ℕ) (W : ℝ) : ℝ :=
  (5 + 2 * keys P) * √(W * n / 2 ^ 256) + crowd P ν n + n.choose (ν + 1) / (2 ^ 128) ^ ν +
    n * ((faker P).stuck + 148 ^ 2 / 2 ^ 129 + nvHide P / 2 ^ 128 + 10 / 2 ^ 256)
/-- **The AES trees hide against quantum queries,** where salts are new. W counts the honest calls as classical queries, and
requests are not rounds. Offsets are neither 0 nor 1. -/
def QuantumHides : Prop := ∀ (P : Params) [Fintype (Pt P)] [Fintype P.St] (ν : ℕ) (G : Type) (RG : G → Type) [∀ g, Nonempty (RG g)]
  (E : Env G RG) (wit : Wits (S := P.S) P.R RG) (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) (j q d h n : ℕ), P.Ok →
  P.G.Exact → P.R.Graded (P.dm + 1) → 0 < ν → Math.Steady E → wit.Valid →
  (∀ s, Leaves (fun y => ∀ x ∈ y, x.1 ∘ .inl ≠ 0 ∧ x.1 ∘ .inl ≠ num 1) (wit s)) → Plays j q d h n p →
  let 𝓔 := Core.beside E (ideal P)
  |𝓔.Pr ((veiled p).via (proving wit (ops P).prove)) - 𝓔.Pr ((simulate ν p).via (replies wit))| ≤
    quantumErr P ν n (Core.work (j * q) d (h + n * npHide P : ℕ))
/-- At the crate's sets, with 2^64 proofs and ν = 2, the error is √(W / 2^169) and a term below 2^-35. -/
def QuantumLevel : Prop := ∀ (P : Params) (W : ℝ), keys P ≤ 2 ^ 10 → nvHide P ≤ 2 ^ 24 → 2 ≤ Fintype.card P.G.Chal → 2 ^ 41 ≤ P.thr →
  P.thr ≤ 2 ^ 64 → 0 ≤ W → quantumErr P 2 (2 ^ 64) W ≤ √(W / 2 ^ 169) + 2 ^ (-35 : ℝ)
end Vrf.Vole.Cipher
