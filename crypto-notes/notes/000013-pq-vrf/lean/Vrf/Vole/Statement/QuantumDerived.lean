import Vrf.Vole.Statement.QuantumHide
import Quantum.Puncture.Statement
/-! # Coins derived from the offset, against quantum queries

lean.py hashes the statement to the salt, and the salt with the offset to the coins. Its labels need not cover the commitments.
The proofs are simulated as long as the attacker does not hash a true statement before it asks for its proof. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Nizk Qrom Quantum
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {G α : Type} {RG : G → Type}
variable {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa co} {F : Faker (hashed T e C sa co)}

/-- The steps of keep after the salt. -/
def Ops.keepAt {Z : Type} {V : Z → Type} (O : Ops R Z V) (F : Faker O) (x : R.St × R.Say) (sent : O.Sent) (σ : O.Salt) :
    Prog Z V (Option (O.Kept F)) := do
  let plan ← sample F.plan
  let some (i, c) := F.found plan | pure none
  let o ← sample (F.opening c); let d ← sample (unif S.Draws); let left ← sample (unif S.Left)
  let some s ← O.T.regrow σ c o | pure none
  pure (some ⟨x, sent, σ, plan, i, c, o, d, left, ← O.look x σ c s d⟩)
/-- The simulator draws the salt of a statement when its proof is asked for, and answers the salt's point by it from then on. -/
def anewHost (A : (hashed T e C sa co).Tells F) (r : X.Sent) : (c : Ask G (Pt R X) R.St Unit) →
    List (R.St × X.Salt × Option ((hashed T e C sa co).Kept F)) → Prober R RG (Pt.Ans (R := R) (X := X))
      (c.Reply RG Pt.Ans (Proof (hashed T e C sa co)) × List (R.St × X.Salt × Option ((hashed T e C sa co).Kept F)))
  | .other g, l => (·, l) <$> call (R := Probe.Reply R RG Pt.Ans) (.other g)
  | .hash (.salt s r'), l => (·, l) <$> ((l.find? fun y => decide (y.1 = s ∧ r' = r)).elim
      (call (R := Probe.Reply R RG Pt.Ans) (.hash (.salt s r'))) fun y => pure y.2.1)
  | .hash z, l => (·, l) <$> A.query (l.map fun y => (y.1, y.2.2)) z
  | .prove s _, l => match l.find? fun y => decide (y.1 = s) with
    | some y => pure (y.2.2.map (·.proof), l)
    | none => do
      let some say ← call (R := Probe.Reply R RG Pt.Ans) (.said s) | pure (none, l)
      let σ ← sample (unif X.Salt)
      let m ← ((hashed T e C sa co).keepAt F (s, say) r σ).via fun z => call (R := Probe.Reply R RG Pt.Ans) (.hash z)
      pure (m.map (·.proof), (s, σ, m) :: l)
def resalted (A : (hashed T e C sa co).Tells F) (r : X.Sent) (p : Asker RG (Pt.Ans (R := R) (X := X)) R.St Unit (Proof (hashed T e C sa co)) α) :
    Prober R RG (Pt.Ans (R := R) (X := X)) α := Prod.fst <$> p.serve (anewHost A r) []
/-- It is counted as the other simulator is. -/
def AnewLifts : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (G α : Type) (RG : G → Type) [∀ g, Nonempty (RG g)]
  (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) e C sa co (F : Faker (hashed T e C sa co)) (A : (hashed T e C sa co).Tells F) r
  (p : Asker RG (Pt.Ans (R := R) (X := X)) R.St Unit (Proof (hashed T e C sa co)) α) (j q d h n k : ℕ), Plays j q d h n p →
  let a := fun c : Probe G (Pt R X) R.St (Bits S.Label) => !(c matches .said _)
  Counted a (· matches .test ..) j q d h (resalted A r p) ∧ Law.Calls (· matches .said _) (resalted A r p) n ∧
  ((∀ x σ, Law.Calls Qrom.all ((hashed T e C sa co).keepAt F x r σ) k) → Counted a (· matches .hash _) j q d (h + n * k) (resalted A r p))

section Finder
variable {Z P : Type} {V : Z → Type} [Fintype R.St] (wit : Wits R RG)
/-- Code that passes all calls on. It knows which statements are true, and notes the requests. -/
def track : Layer Unit (Ask.Reply (S := R.St) (W := Unit) RG V P) α Unit (Ask.Reply (S := R.St) (W := Unit) RG V P) α :=
  let up (c : Ask G Z R.St Unit) := call (R := Two (Ask.Reply RG V P) fun _ : Empty => Unit) (.inl c)
  { σ := (R.St → Bool) × List R.St, Z := Empty, V := fun _ => Unit, ν := fun _ => .pure (),
    first := fun _ => (fun t => ((), t, [])) <$> all fun s => Option.isSome <$> (wit s).via fun g => up (.other g),
    host := fun c u => (·, u.1, match c with | .prove s _ => s :: u.2 | _ => u.2) <$> up c,
    last := fun a _ => pure a }
/-- **The finder** runs the attacker once, and measures before each layer whether it queries the point of a true statement
that has not been requested. It reads the truth of all statements first. A reduction makes one check for each query instead. -/
def finder (point : R.St → Z) (A : Attacker Unit (Ask G Z R.St Unit) (Ask.Reply RG V P) α) : Asker RG V R.St Unit P Prop :=
  (∃ b, · = .found b) <$> aside (track (α := α) wit).ν ((Puncture.watched (track wit) A
    (fun u c => ∃ s, c = .hash (point s) ∧ u.1 s ∧ s ∉ u.2) Puncture.none').shadow ())
end Finder

/-- The finder keeps the attacker's counts. -/
def FinderPlays : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) [Fintype R.St] (G Z P : Type) (RG : G → Type) (V : Z → Type)
  [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] (wit : Wits R RG) (point : R.St → Z)
  (A : Attacker Unit (Ask G Z R.St Unit) (Ask.Reply RG V P) Prop) (q d h n : ℕ),
  A.Meets (· matches .hash _) (Law.Plain (fun c => !(c matches .prove ..)) · 1) q d h → Law.Calls (· matches .prove ..) (A.tree ()).skel n →
  Plays 1 q d h n (finder wit point A)
/-- **Derived coins.** The salt and the digests have M values or more. found is the finder's chance against the simulator. -/
def LeanDerived : Prop := ∀ (F : LeanForm) [Fintype F.R.St] (r : F.z.Sent) (G : Type) (RG : G → Type) (E : Env G RG)
  (wit : Wits (S := F.S) F.R RG) (A : Attacker Unit (Ask G (Pt (S := F.S) F.R F.X) F.R.St Unit) (Ask.Reply RG Pt.Ans (Proof F.ops)) Prop) (q d h n : ℕ) (M : ℝ),
  F.G.Exact → F.R.Graded (F.dm + 1) → Finite (Pt (S := F.S) F.R F.X) → F.co = .derived r → F.sa = .hashed →
  0 < M → M ≤ card F.z.Salt → M ≤ card F.z.D → Math.Steady E → wit.Valid →
  A.Meets (· matches .hash _) (Law.Plain (fun c => !(c matches .prove ..)) · 1) q d h →
  Law.Calls (· matches .prove ..) (A.tree ()).skel n →
  let sim (p : Asker RG (Pt.Ans (S := F.S) (R := F.R) (X := F.X)) F.R.St Unit (Proof F.ops) Prop) :=
    (rom E Pt.law).Pr ((resalted (hashedTells F.faker (F.tells _ F.faker)) r p).via wit.answer)
  let found := sim (finder wit (Pt.salt · r) A)
  let J : ℝ := 4 * F.R.more + 14
  let x := 2 * J * √(q * d * n / M); let e := J * (h * n / M + n ^ 2 / M) + 2 * n * F.faker.stuck
  |(rom E Pt.law).Pr ((A.shadow ()).via (proving wit F.ops.prove)) - sim (A.shadow ())| ≤
    √(4 * d + 1) * (√(found + e) + x) + x + e
end Vrf.Vole
