import Vrf.Vole.AesHide.Statement.Unveil
/-! # The simulator with padded checks

A plain check takes any function of the witness, so a game that offers it to all players gives the witness away. Here the owner
holds a pad for each hidden leaf and label of each statement, and a check passes only for a guess at the pad plus that function.
With uniform pads no check passes for more than a share 2^-128. The simulator for such checks has the law of the first one. -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Finset Function
namespace Padded
variable {P : Params} {G α : Type} {RG : G → Type}

/-- A hidden leaf or a hidden label. -/
abbrev Group (P : Params) := Fin P.G.τ ⊕ P.G.E
abbrev Pads (P : Params) := Group P → Blk
abbrev Secret (P : Params) := Bits P.S.Wit × Pads P
/-- A test (s, δ), or a check (s, group, f, y). -/
abbrev Trial (P : Params) := (P.St × Blk) ⊕ P.St × Group P × (Bits P.S.Wit → Blk) × Blk
def Trial.st : Trial P → P.St | .inl t => t.1 | .inr t => t.1
def Trial.Passes (x : Secret P) : Trial P → Prop | .inl t => x.1 ∘ .inl = t.2 | .inr t => x.2 t.2.1 + t.2.2.1 x.1 = t.2.2.2
/-- The side world, the plain oracles, whether a statement has a witness, and trials. -/
abbrev Call (P : Params) (G : Type) := ((G ⊕ Z P) ⊕ P.St) ⊕ Trial P
abbrev Reply (P : Params) (RG : G → Type) : Call P G → Type :=
  Two (Two (Two RG (V P)) fun _ => Bool) fun _ => Option (Secret P)
abbrev Sim (P : Params) (RG : G → Type) := Prog (Call P G) (Reply P RG)
/-- The owner's answers, where a holds the pads. A trial that passes gives the witness and the pads of its statement. -/
def replies (wit : Wits (S := P.S) P.R RG) (a : P.St → Pads P) : (c : Call P G) → World RG (V P) (Reply P RG c)
  | .inl (.inl c) => call c
  | .inl (.inr s) => Option.isSome <$> Core.left (wit s)
  | .inr t => (·.bind fun x => if t.Passes (x.1, a t.st) then some (x.1, a t.st) else none) <$> Core.left (wit t.st)
def plainly (z : Z P) : Sim P RG (V P z) := call (R := Reply P RG) (.inl (.inl (.inr z)))
def said (s : P.St) : Sim P RG Bool := call (R := Reply P RG) (.inl (.inr s))
def trying {β : Type} (t : Trial P) (yes : Secret P → Sim P RG β) (no : Sim P RG β) : Sim P RG β := do
  (← call (R := Reply P RG) (.inr t)).elim no yes
/-- The hidden answer: the block of the simulator plus the pad of its group. -/
def ans (y : Kept P) (x : Secret P) : Slot P → Blk
  | .inl p => y.ans x.1 (.inl p)
  | .inr (.inl p) => x.2 (.inl p.1) + y.ans x.1 (.inr (.inl p))
  | .inr (.inr e) => x.2 (.inr e.1) + y.ans x.1 (.inr (.inr e))
def isArg (y : Kept P) (j : Slot P) (x : Blk) : Trial P := .inl (y.m.s, x + (y.told 0).arg j)
def isAns (y : Kept P) : Slot P → Blk → Trial P
  | .inl p, x => .inl (y.m.s, invFun (fun s => orth s + (part y.m.c p.1 p.2.succ + 1) • s) (x + (y.told 0).node p))
  | .inr (.inl p), x => .inr (y.m.s, .inl p.1, (y.ans · (.inr (.inl p))), x)
  | .inr (.inr e), x => .inr (y.m.s, .inr e.1, (y.ans · (.inr (.inr e))), x)
/-- As Cipher.answer. -/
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
        | ν + 1 => trying (.inl (y.m.s, h.choose)) (fun w => pure (Core.both (y.coins w.1 K) x)) (rest ν _)) else rest ν _
    | .inr (.inl (k, fwd, x)) => if h : ∃ j, y.m.key j = k then (match ν with
        | 0 => plainly _
        | ν + 1 =>
          let j := h.choose; let E (x : Blk) : Sim P RG Blk := answer ν l (.inr (.inl (k, fwd, x)))
          if fwd then trying (isArg y j x) (fun w => pure (ans y w j)) do
            let v ← E x; trying (isAns y j v) (fun w => E ((y.told w.1).arg j)) (pure v)
          else trying (isAns y j x) (fun w => pure ((y.told w.1).arg j)) do
            let v ← E x; trying (isArg y j v) (fun w => E (ans y w j)) (pure v)) else answer ν l _
variable [Fintype (Pt P)] (ν : ℕ)
def keep (l : Shelf P) (s : P.St) (σ : Dg) : Sim P RG (Option (Kept P)) := do
  let t ← sample (lots σ); let x ← sample (unif (Open P × P.S.Draws))
  ((faker P).found t.plan).elim (pure none) fun y => (fun r => some ⟨t, r.1, r.2⟩) <$>
    (record (rest s 0 (t.plan, x) y.1 y.2) []).via fun z =>
      ((t.D.at z).or (if t.D.Starts z then some (tab t.B z) else none)).elim (answer ν l z) pure
def host : (c : Ask G (Z P) P.St Unit) → Shelf P → Sim P RG (c.Reply RG (V P) (Proof (ops P)) × Shelf P)
  | .other g, l => (·, l) <$> call (R := Reply P RG) (.inl (.inl (.inl g)))
  | .hash z, l => (·, l) <$> answer ν l z
  | .prove s _, l => match l.find? fun y => decide (y.1 = s) with
    | some y => pure (y.2.2.map (·.m.π), l)
    | none => do
      let σ ← sample (unif Dg)
      let y ← (do if ← said s then keep ν l s σ else pure none)
      pure (y.map (·.m.π), (s, σ, y) :: l)
/-- **The simulator,** for players and for finders. -/
def simulate (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) : Sim P RG α := Prod.fst <$> p.serve (host ν) []
def served (B : Finder P RG α) : Sim P RG α := Prod.fst <$> B.serve (fun | .inl c, l => host ν c l | .inr s, l => (·, l) <$> said s) []

/-- For all pads and under every host below, the simulators have the laws of the first ones. -/
def Alike : Prop := ∀ (P : Params) [Fintype (Pt P)] (ν : ℕ) (G α : Type) (RG : G → Type) (wit : Wits (S := P.S) P.R RG) a, P.Ok →
  (∀ p : Asker RG (V P) P.St Unit (Proof (ops P)) α,
    ((simulate ν p).via (replies wit a)).Same ((Cipher.simulate ν p).via (Cipher.replies wit))) ∧
  ∀ B : Finder P RG α, ((served ν B).via (replies wit a)).Same ((Cipher.served ν B).via (Cipher.replies wit))
/-- **QuantumHides with padded checks,** for uniform pads. -/
def Hides : Prop := ∀ (P : Params) [Fintype (Pt P)] [Fintype P.St] (ν : ℕ) (G : Type) (RG : G → Type) [∀ g, Nonempty (RG g)]
  (E : Env G RG) (wit : Wits (S := P.S) P.R RG) (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) (j q d h n : ℕ), P.Ok →
  P.G.Exact → P.R.Graded (P.dm + 1) → 0 < ν → Math.Steady E → wit.Valid →
  (∀ s, Leaves (fun y => ∀ x ∈ y, x.1 ∘ .inl ≠ 0 ∧ x.1 ∘ .inl ≠ num 1) (wit s)) → Plays j q d h n p →
  let 𝓔 := Core.beside E (ideal P)
  |𝓔.Pr ((veiled p).via (proving wit (ops P).prove)) -
    𝓔.Pr (do let a ← sample (unif (P.St → Pads P)); (simulate ν p).via (replies wit a))| ≤
    quantumErr P ν n (Core.work (j * q) d (h + n * npHide P : ℕ))
/-- The marks of trials, of calls of the plain oracles, of calls of the side world, and of questions on statements. -/
def onTrial : Call P G → Bool := Sum.isRight
def onPlain : Call P G → Bool | .inl (.inl (.inr _)) => true | _ => false
def onSide : Call P G → Bool | .inl (.inl (.inl _)) => true | _ => false
def onSaid : Call P G → Bool | .inl (.inr _) => true | _ => false
/-- The counts of Tests hold. -/
def Counts : Prop := ∀ (P : Params) [Fintype (Pt P)] (G α : Type) (RG : G → Type) [∀ g, Nonempty (RG g)] (ν : ℕ), 0 < ν →
  let o : Call P G → Bool := fun c => !onSaid c
  (∀ l z, Qrom.Reads o onTrial (answer (RG := RG) ν l z) (2 ^ (ν + 1) - 2) ∧ Qrom.Reads o onPlain (answer (RG := RG) ν l z) (2 ^ ν)) ∧
  ∀ (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) (j q d h n : ℕ), Plays j q d h n p → let h' := h + n * (2 * nvHide P)
    Qrom.Counted o onTrial (j * (2 ^ (ν + 1) - 2)) q d ((2 ^ (ν + 1) - 2) * h') (simulate ν p) ∧
    Qrom.Counted o onPlain (j * 2 ^ ν) q d (2 ^ ν * h') (simulate ν p) ∧ Law.Calls onSaid (simulate ν p) n ∧
    ∀ g, Qrom.Counted (fun c => !(c matches .prove ..)) (· matches .other _) j q d g p → Qrom.Counted o onSide j q d g (simulate ν p)
/-- Whatever the function, the guess and the witness, a check passes for a share 2^-128 of the pads. -/
def Share : Prop := ∀ (P : Params) (s : P.St) g f y (w : Bits P.S.Wit),
  Core.mass (unif (Pads P)) {a | Trial.Passes (w, a) (.inr (s, g, f, y))} = 1 / 2 ^ 128
end Padded
end Vrf.Vole.Cipher
