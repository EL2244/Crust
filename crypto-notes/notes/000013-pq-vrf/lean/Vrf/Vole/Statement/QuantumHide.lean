import Vrf.Vole.Statement.Explain
import Vrf.Math.Steady
/-! # Zero knowledge against quantum queries, on hashed trees (designs/d-symmetric/proofs.md, section 8)

The player queries the hashes and a side world of tables in superposition, and asks for proofs classically. The witness of a
statement is fixed by the side world, and does not read the proof's hashes. The simulator has no witness. It may test one guess at
the cut witness for each query, and it gets the further messages of a requested statement, which these claims do not hide. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Nizk Qrom
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z G α : Type} {V : Z → Type} {RG : G → Type}

/-- The simulator's calls. said gives the further messages of a statement that has a witness, and test gives the witness
for a right guess at its cut. -/
inductive Probe (G Z St L : Type) | other (g : G) | hash (z : Z) | said (s : St) | test (s : St) (δ : L)
abbrev Probe.Reply (R : Rel S.K S.Wit S.Pad) (RG : G → Type) (V : Z → Type) : Probe G Z R.St (Bits S.Label) → Type
  | .other g => RG g | .hash z => V z | .said _ => Option R.Say | .test .. => Option (Bits S.Wit)
abbrev Prober (R : Rel S.K S.Wit S.Pad) (RG : G → Type) (V : Z → Type) := Prog (Probe G Z R.St (Bits S.Label)) (Probe.Reply R RG V)
/-- The witness and the further messages of each statement, read from the side world. A constant map is a case. -/
abbrev Wits (R : Rel S.K S.Wit S.Pad) (RG : G → Type) := R.St → Prog G RG (Option (Bits S.Wit × R.Say))
def Wits.Valid (wit : Wits R RG) : Prop := ∀ s, NoDraw (wit s) ∧
  Leaves (fun y => ∀ x ∈ y, R.Holds (s, x.2) x.1 ∧ (Nonempty S.E → S.cut x.1 ≠ 0)) (wit s)
def Wits.answer (wit : Wits R RG) : (c : Probe G Z R.St (Bits S.Label)) → World RG V (c.Reply R RG V)
  | .other g => call (R := Two RG V) (.inl g)
  | .hash z => call (R := Two RG V) (.inr z)
  | .said s => Option.map (·.2) <$> Core.left (wit s)
  | .test s δ => (·.bind fun x => if S.cut x.1 = δ then some x.1 else none) <$> Core.left (wit s)
/-- The real world. -/
def proving {P : Type} (wit : Wits R RG) (prove : R.St × R.Say → Bits S.Wit → Prog Z V (Option P)) :
    (c : Ask G Z R.St Unit) → World RG V (c.Reply RG V P)
  | .other g => call (R := Two RG V) (.inl g)
  | .hash z => call (R := Two RG V) (.inr z)
  | .prove s _ => do (← Core.left (wit s)).elim (pure none) fun x => own (prove (s, x.2) x.1)

namespace Ops
variable (O : Ops R Z V) (F : Faker O)
/-- All that the simulator keeps of a proof. -/
structure Kept where
  (x : R.St × R.Say) (sent : O.Sent) (σ : O.Salt) (plan : F.Plan) (i : Fin O.C.counters) (c : S.Chal) (o : O.T.Open)
  (d : S.Draws) (left : S.Left) (v : O.Seen)
/-- The steps of fake, with the left-over coins. -/
def keep (x : R.St × R.Say) : Prog Z V (Option (O.Kept F)) := do
  let sent ← O.nonce; let σ ← O.salt x.1 sent; let plan ← sample F.plan
  let some (i, c) := F.found plan | pure none
  let o ← sample (F.opening c); let d ← sample (unif S.Draws); let left ← sample (unif S.Left)
  let some s ← O.T.regrow σ c o | pure none
  pure (some ⟨x, sent, σ, plan, i, c, o, d, left, ← O.look x σ c s d⟩)
variable {O F}
def Kept.proof (m : O.Kept F) : Proof O := O.shown m.d m.v m.sent m.i m.o
def Kept.unseen (m : O.Kept F) (w : Bits S.Wit) : S.Unseen := explain m.x w m.c m.d m.left m.v
variable (O F)
/-- The guess that a point stands for, and the answer at a hidden point once the witness is known. -/
structure Tells where
  guess : O.Kept F → Z → Option (Bits S.Label)
  tell : O.Kept F → Bits S.Wit → (z : Z) → Option (V z)
variable {O F} (T : O.Tells F) (once : Prop)
/-- A query gets an installed answer, or the hidden one after a right guess, or the oracle's. -/
def Tells.query (l : List (R.St × Option (O.Kept F))) (z : Z) : Prober R RG V (V z) :=
  match l.findSome? fun y => y.2.bind fun m => F.install m.plan m.v.h z with
  | some v => pure v
  | none => match l.findSome? fun y => y.2.bind fun m => (T.guess m z).map (m, ·) with
    | none => call (R := Probe.Reply R RG V) (.hash z)
    | some (m, δ) => do
      ((← call (R := Probe.Reply R RG V) (.test m.x.1 δ)).bind (T.tell m · z)).elim (call (R := Probe.Reply R RG V) (.hash z)) pure
def Tells.host : (c : Ask G Z R.St Unit) → List (R.St × Option (O.Kept F)) →
    Prober R RG V (c.Reply RG V (Proof O) × List (R.St × Option (O.Kept F)))
  | .other g, l => (·, l) <$> call (R := Probe.Reply R RG V) (.other g)
  | .hash z, l => (·, l) <$> T.query l z
  | .prove s _, l => match l.find? fun y => decide (once ∧ y.1 = s) with
    | some y => pure (y.2.map (·.proof), l)
    | none => do
      let some say ← call (R := Probe.Reply R RG V) (.said s) | pure (none, l)
      let m ← (O.keep F (s, say)).via fun z => call (R := Probe.Reply R RG V) (.hash z)
      pure (m.map (·.proof), (s, m) :: l)
/-- **The simulator.** -/
def Tells.simulate (p : Asker RG V R.St Unit (Proof O) α) : Prober R RG V α := Prod.fst <$> p.serve (T.host once) []
end Ops

/-- A quantum player: q slots in d layers, j hash calls in a routine, h classical hash calls, and n requests. -/
def Plays {St P : Type} (j q d h n : ℕ) (p : Asker RG V St Unit P α) : Prop :=
  Counted (fun c => !(c matches .prove ..)) (· matches .hash _) j q d h p ∧ Law.Calls (· matches .prove ..) p n
/-- The simulator lifts. It makes one test for each query at most, none for a request, and said is asked classically. -/
def Lifts : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z G α : Type) (V : Z → Type) (RG : G → Type)
  [∀ z, Nonempty (V z)] [∀ g, Nonempty (RG g)] (O : Ops R Z V) (F : Faker O) (T : O.Tells F) once
  (p : Asker RG V R.St Unit (Proof O) α) (j q d h n k : ℕ), Plays j q d h n p →
  let a := fun c : Probe G Z R.St (Bits S.Label) => !(c matches .said _)
  (∀ l, Law.Pointwise (fun c => !(c matches .prove ..)) a 2 (T.host (RG := RG) once) ∧
    ∀ z, Reads a (· matches .test ..) (T.query (RG := RG) l z) 1) ∧
  Counted a (· matches .test ..) j q d h (T.simulate once p) ∧ Law.Calls (· matches .said _) (T.simulate once p) n ∧
  ((∀ x, Law.Calls Qrom.all (O.keep F x) k) → Counted a (· matches .hash _) j q d (h + n * k) (T.simulate once p))
/-- Let wires compute each witness of s from its cut, and let all witnesses of s have one cut. Then a test computes the wires and
evaluates the relation. -/
def TestsPublic : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z G : Type) (V : Z → Type) (RG : G → Type) (wit : Wits R RG) s δ
  (wires : R.Say → Bits S.Label → Bits S.Wit), wit.Valid → (∀ a w, R.Holds (s, a) w → wires a (S.cut w) = w) →
  (∀ a w w', R.Holds (s, a) w → R.Holds (s, a) w' → S.cut w = S.cut w') →
  wit.answer (V := V) (.test s δ) = (·.bind fun a => let w := wires a δ
    if S.cut w = δ ∧ R.Holds (s, a) w then some w else none) <$> wit.answer (.said s)

/-! ## Hashed forms -/
section Hashed
variable {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa co}
/-- Each user has a key of its own for the coins. -/
def Coins.rekey {Key Sent : Type} (κ : Key) : Coins Key Sent → Coins Key Sent | .keyed r _ => .keyed r κ | c => c
def rekeyed (κ : X.Key) (x : R.St × R.Say) (w : Bits S.Wit) : Run X R (Option (Proof (hashed T e C sa co))) :=
  Option.map (fun π => ⟨π.sent, π.fix, π.garbled, π.opening, π.hidden, π.later⟩) <$> (hashed T e C sa (co.rekey κ)).prove x w
/-- Labels are guesses in each form. A form adds its hidden nodes and leaves. -/
def hashedTells (F : Faker (hashed T e C sa co)) (more : (hashed T e C sa co).Tells F) : (hashed T e C sa co).Tells F where
  guess m
    | .label σ t k l => if σ = m.σ ∧ t = X.tag fun i j => (m.v.t i j).1 then some (l + m.v.lab k) else none
    | z => more.guess m z
  tell m _w
    | .label _ _ k _ => some ((m.unseen _w).2.2 k)
    | z => more.tell m _w z
/-- The gap between the real prover, with a uniform key for each user, and the simulator, is at most ε. -/
def QHides (F : Faker (hashed T e C sa co)) (more : (hashed T e C sa co).Tells F) (one : Bool) (ε : (W n : ℝ) → (W' : ℝ) → ℝ) : Prop :=
  ∀ (G U : Type) [Fintype U] (RG : G → Type) (E : Env G RG) (wit : Wits R RG) (owner : R.St → U)
    (p : Asker RG Pt.Ans R.St Unit (Proof (hashed T e C sa co)) Prop) (j q d h n : ℕ),
    Math.Steady E → wit.Valid → Plays j q d h n p → (one → j ≤ 1) →
    |(rom E Pt.law).Pr (do let κ ← sample (unif (U → X.Key)); p.via (proving wit fun x => rekeyed (κ (owner x.1)) x)) -
      (rom E Pt.law).Pr (((hashedTells F more).simulate co.once p).via wit.answer)| ≤
      ε (Core.work (j * q) d h) n (Core.work q d (h + n + 1))
end Hashed
def Coins.Underived {Key Sent : Type} : Coins Key Sent → Prop | .derived _ => False | _ => True
/-- The load of a key for coins. -/
def Coins.load {Key Sent : Type} [Fintype Key] : Coins Key Sent → ℝ | .keyed .. => 1 / card Key | _ => 0
/-- Two requests meet in a salt. W' counts the requests as queries (Vrf.Select.selection). -/
def meet {St Key Sent Salt : Type} [Fintype Sent] [Fintype Salt] (sa : Salting St Sent Salt) (co : Coins Key Sent) (n W' : ℝ) : ℝ :=
  (match co with | .fresh => n ^ 2 / 2 / card Sent | _ => 0) +
  match sa, co with | .hashed, _ => W' ^ 2 / card Salt | .bare _, .fresh | .direct _, _ => 0 | .bare _, _ => 1

namespace LeanForm
variable (F : LeanForm) (C : (leanSpace F.G F.Head F.Tail F.Pad F.Com F.dm F.ln F.z).Chain F.R)
/-- A hidden node or leaf is the offset plus the siblings above it. Derived coins are a hash of the offset. -/
def tells (K : Faker (leanOps F.G F.z C F.sa F.co)) : (leanOps F.G F.z C F.sa F.co).Tells K where
  guess m
    | .node σ ⟨i, t, p⟩ s => if σ = m.σ ∧ p = F.G.path m.c ⟨i, t⟩ then some (s + above F.G m.o i (t + 1)) else none
    | .leaf σ i j s => if σ = m.σ ∧ j = part m.c i then some (s + above F.G m.o i (F.G.n i + 1)) else none
    | .coins s σ δ => if σ = m.σ ∧ s = (if F.z.binds then some m.x.1 else none) ∧ F.co matches .derived _ then some δ else none
    | _ => none
  tell m w
    | .node _ ⟨i, t, _⟩ _ => some ((leanHidden F.G (w ∘ .inl) m.c m.o).2 ⟨i, t⟩)
    | .leaf _ i .. => some ((m.unseen w).1 i)
    | .coins .. => some ((leanHidden F.G (w ∘ .inl) m.c m.o).1, (m.unseen w).2.1)
    | _ => none
def QHides (d : C.D → F.z.D) (n : C.counters = F.z.counters) (one : Bool) (ε : (stuck W n W' : ℝ) → ℝ) : Prop :=
  let K := leanFaker F.G F.z C d n F.sa F.co
  Vole.QHides K (F.tells C K) one (ε K.stuck)
/-- A premise of all claims. -/
def Fine : Prop := F.G.Exact ∧ F.R.Graded (F.dm + 1) ∧ Finite (Pt (S := F.S) F.R F.X) ∧ F.co.Underived
/-- With fibres of at most B points, the chance of a list of commitments, and the chance of a larger fibre. -/
def spread (B : ℕ) : ℝ := (B : ℝ) ^ (∑ i, (F.G.n i + 1)) / (2 ^ card F.Head) ^ F.G.τ
def fibre (B : ℕ) : ℝ := card F.z.Salt * (∑ i, (F.G.n i + 1) : ℕ) * 2 ^ card F.Head / (B + 1).factorial
end LeanForm
namespace Whole
variable (F : Whole) (C : F.X.Chain F.R)
def QHides (d : C.D → F.z.D) (n : C.counters = F.z.counters) (one : Bool) (ε : (stuck W n W' : ℝ) → ℝ) : Prop :=
  let K := wholeFaker F.G F.z F.tree F.cap C d n F.sa F.co
  Vole.QHides K ⟨fun _ _ => none, fun _ _ _ => none⟩ one (ε K.stuck)
def Fine : Prop := F.G.Exact ∧ F.R.Graded (F.dm + 1) ∧ Finite (Pt (S := F.S) F.R F.X) ∧ F.co.Underived ∧ F.z.covers
/-- The chance that five seeds of some node give the same commitments. -/
def classes : ℝ := card F.z.Salt * (F.tree.1.leaves ++ F.tree.2.leaves).length * (card F.Seed).choose 5 *
  (1 / card F.Com ^ 4 + (16 / card F.Seed ^ 2) ^ 4)
end Whole
/-- The price of J digests with M values. -/
def chained (J : ℕ) (M W n : ℝ) : ℝ := J * (4 * √(W * n / M) + 4 * n ^ 2 / M)

/-- **Hash trees.** Each hash takes the statement, and the transcript runs. -/
def WholeRuns : Prop := ∀ (F : Whole) e, F.Fine → F.sa matches .direct _ →
  F.QHides (running (S := F.S) F.R F.X e) e rfl false fun stuck W n W' =>
    √(W * (max (1 / card F.Seed : ℝ) (1 / card F.Com ^ F.G.τ) + stuck)) + 2 * (n * stuck + meet F.sa F.co n W') + √(W * F.co.load)
/-- The same for correlated trees, whether or not labels cover the commitments. -/
def LeanRuns : Prop := ∀ (F : LeanForm) e, F.Fine → F.sa matches .direct _ →
  F.QHides (running (S := F.S) F.R F.X e) e rfl false fun stuck W n W' =>
    √(W * (max (1 / 2 ^ card F.Head : ℝ) (1 / card F.Com ^ F.G.τ) + stuck)) + 2 * (n * stuck + meet F.sa F.co n W') + √(W * F.co.load)
/-- The terms that any salt adds, for commitments whose list has the chance η but for tables of chance β. -/
def salted (N η β load stuck W n meet : ℝ) : ℝ :=
  √(W / N) + 2 * (√(W * η) + β + meet) + 2 * (n * stuck + meet) + √(W * load)
/-- **Correlated hash trees**, with any salt, and **with digests**. -/
def LeanSalted : Prop := ∀ (F : LeanForm) (B : ℕ), F.Fine → F.z.covers → 2 ^ card F.Head ≤ card F.Com →
  let ε := fun stuck W n W' => salted (2 ^ card F.Head) (F.spread B) (F.fibre B) F.co.load stuck W n (meet F.sa F.co n W')
  (∀ e, F.QHides (running (S := F.S) F.R F.X e) e rfl true ε) ∧
  F.QHides (digests (S := F.S) F.R F.X) id rfl true fun stuck W n W' => ε stuck W n W' + chained (F.R.more + 3) (card F.z.D) W n
/-- One hash tree, with any salt and with digests. -/
def WholeSalted : Prop := ∀ (F : Whole), F.Fine →
  let ε := fun stuck W n W' => salted (card F.Seed) (16 / card F.Seed ^ 2) F.classes F.co.load stuck W n (meet F.sa F.co n W')
  (∀ e, F.QHides (running (S := F.S) F.R F.X e) e rfl true ε) ∧
  F.QHides (digests (S := F.S) F.R F.X) id rfl true fun stuck W n W' => ε stuck W n W' + chained (F.R.more + 3) (card F.z.D) W n
/-- In numbers: 128-bit offsets, nine trees or more, at most 128 turns, 256-bit salts, fibres of 2^7. -/
def LeanSizes : Prop := ∀ F : LeanForm, card F.Head = 128 → 9 ≤ F.G.τ → ∑ i, (F.G.n i + 1) ≤ 128 → card F.z.Salt = 2 ^ 256 →
  F.spread 128 ≤ 1 / 2 ^ 252 ∧ F.fibre 128 ≤ 1 / 2 ^ 290
/-- The same for one tree: 128-bit seeds, 256-bit salts and commitments, and at most 2^15 leaves. -/
def WholeSizes : Prop := ∀ F : Whole, card F.Seed = 2 ^ 128 → card F.z.Salt = 2 ^ 256 → card F.Com = 2 ^ 256 →
  (F.tree.1.leaves ++ F.tree.2.leaves).length ≤ 2 ^ 15 → F.classes ≤ 1 / 2 ^ 103
/-- With digests the simulator makes at most nv hash calls for a request. -/
def KeepCalls : Prop := (∀ (F : LeanForm) x, Law.Calls Qrom.all (F.ops.keep F.faker x) (nv F.S F.R)) ∧
  ∀ (F : Whole) x, Law.Calls Qrom.all (F.ops.keep F.faker x) (nv F.S F.R)
end Vrf.Vole
