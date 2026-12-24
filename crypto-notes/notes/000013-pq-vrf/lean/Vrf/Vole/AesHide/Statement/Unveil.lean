import Vrf.Vole.AesHide.Statement.Quantum
import Vrf.Qrom.Statement.Damp
/-! # The AES trees against quantum queries, where salts may be hashed early

QuantumHides veils each salt until its proof is requested. Without the veil the gap grows by the chance that a named finder
names a statement that has a witness and was not requested. The spy and the seeker run against the simulator, and lose a
factor of the depth. The damped finder (Vrf.Qrom.Damp) loses 2 + ln d only, but it reads the salts early, and so runs beside real proofs. -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Quantum Quantum.Puncture Quantum.Textbook
variable {P : Params} {G α : Type} {RG : G → Type} {S : Regs}

abbrev Asked (P : Params) (G : Type) := Ask G (Z P) P.St Unit
abbrev Told (P : Params) (RG : G → Type) : Asked P G → Type := Ask.Reply RG (V P) (Proof (ops P))
/-- The player's calls, and a check that says whether a statement has a witness. -/
abbrev Chk (P : Params) (G : Type) := Asked P G ⊕ P.St
abbrev Checked (P : Params) (RG : G → Type) : Chk P G → Type := Two (Told P RG) fun _ => Bool
abbrev Finder (P : Params) (RG : G → Type) := Prog (Chk P G) (Checked P RG)
def check (s : P.St) : Finder P RG Bool := call (R := Checked P RG) (.inr s)
def pass (c : Asked P G) : Finder P RG (Told P RG c) := call (R := Checked P RG) (.inl c)
/-- Requests for statements with no witness are refused. The state lists the others. -/
def guard : (c : Asked P G) → List P.St → Finder P RG (Told P RG c × List P.St)
  | .prove s u, L => do if ← check s then (·, s :: L) <$> pass (.prove s u) else pure (none, L)
  | c, L => (·, L) <$> pass c
def guarded (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) : Finder P RG α := Prod.fst <$> p.serve guard []
/-- The statement whose salt the call asks for, if it was not requested. -/
def early (L : List P.St) : Asked P G → Option P.St | .hash (.inl (.salt s)) => if s ∈ L then none else some s | _ => none
def probe (L : List P.St) (c : Asked P G) : Finder P RG Bool := (early L c).elim (pure false) check

/-! ## Finders -/
/-- Each slot gets one more bit. -/
abbrev flagged (S : Regs) : Regs := { X := S.X, V := S.V × ZMod 2, W := S.W, K := S.K }
def unflag : (flagged S).Basis ≃ S.Basis × (Fin S.K → ZMod 2) where
  toFun z := ((z.1, fun u => (z.2.1 u).1, z.2.2), fun u => (z.2.1 u).2)
  invFun y := (y.1.1, fun u => (y.1.2.1 u, y.2 u), y.1.2.2)
/-- The routine that adds to the bit whether the query of f asks early for the salt of a statement with a witness. -/
def flag (L : List P.St) : Prog (Asked P G) (Told P RG) S.V → Finder P RG (flagged S).V
  | .ask c _ => (fun b => (0, if b then 1 else 0)) <$> probe L c | _ => pure 0
/-- **The spy.** Before each layer it computes the bits by checks, measures whether one is set, and clears them. At a find it
measures the queries. It outputs the points with the list of requests. -/
def spying : Tree S (Asked P G) (Told P RG) α → List P.St → Tree (flagged S) (Chk P G) (Checked P RG) (Option (Set (Asked P G) × List P.St))
  | .ret _, _ => .ret none
  | .draw p k, L => .draw p fun b => spying (k b) L
  | .ask c k, L => after (probe L c) fun b => if b then .ret (some ({c}, L)) else after (guard c L) fun r => spying (k r.1) r.2
  | .act m op k, L => .act m (fun o => Unrolled.widen unflag (op o)) fun o => spying (k o) L
  | .layer l f k, L => .layer l (fun x => flag L (f x)) <| .act 2 (test (fun z => (unflag z).2 ≠ 0) fun _ => False) fun o =>
      .layer l (fun x => flag L (f x)) <| match o with
      | 0 => .layer l (fun x => (fun r => (r.1, 0)) <$> (f x).serve guard L) (spying k L)
      | 1 => .act _ (fun o => Unrolled.widen unflag (measure S o)) fun o =>
          .ret (some ({c | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = c) l f z}, L))
      | 2 => .ret none
abbrev Foe (P : Params) (RG : G → Type) := Attacker Unit (Asked P G) (Told P RG) Prop
def spy (A : Foe P RG) : Finder P RG (Option (Set (Asked P G) × List P.St)) :=
  (spying (A.tree ()) []).shadow (Unrolled.beside unflag 0 A.start)
def hashing : Asked P G → Bool := (· matches .hash _)
/-- **The seeker** measures one of m layers, or stops at one of m classical calls. It makes no check in superposition. -/
def seeker (A : Foe P RG) (quantum : Bool) (m : ℕ) : Finder P RG (Option (Set (Asked P G) × List P.St)) := do
  let j ← sample (unif (Fin (m - 1 + 1))); (extract guard none' hashing quantum (A.tree ()) [] j).shadow A.start
/-- The verdict: one of the points asks early for the salt of a statement with a witness. -/
def named [Fintype P.St] (r : Option (Set (Asked P G) × List P.St)) : Finder P RG Prop :=
  (fun t => ∃ y ∈ r, ∃ c ∈ y.1, ∃ s ∈ early y.2 c, t s = true) <$> all check
/-- The two hosts of the damped finder. Early salts come from T, but for statements with a witness if bare is set. -/
def cloak (bare : Bool) (c : Asked P G) (u : (P.St → Dg) × List P.St) :
    Prog (Chk P G ⊕ Empty) (Two (Checked P RG) fun _ => Unit) (Told P RG c × (P.St → Dg) × List P.St) := Core.left <| match c with
  | .hash (.inl (.salt s)) => (·, u) <$> if s ∈ u.2 then pass _ else if bare then do if ← check s then pass _ else pure (u.1 s)
      else pure (u.1 s)
  | c => (fun r => (r.1, u.1, r.2)) <$> guard c u.2
def cloaked [Fintype P.St] (bare : Bool) : Layer Unit (Told P RG) Prop Unit (Checked P RG) Prop :=
  ⟨_, Empty, fun _ => Unit, fun _ => .pure (), fun _ => (fun T => ((), T, [])) <$> sample (unif (P.St → Dg)), cloak bare, fun a _ => pure a⟩
/-- **The damped finder,** which checks the point that it outputs. -/
def damper [Fintype P.St] (A : Foe P RG) (d J : ℕ) : Finder P RG Prop := (· = true) <$> aside (cloaked false).ν
  ((Qrom.Damp.finder (cloaked false) A (cloak true) (fun c => !(c matches .prove ..)) d J).shadow () >>= fun r =>
    r.elim (pure false) fun y => Core.left (probe y.2.2.2 y.2.1))

/-! ## Worlds and claims -/
variable (wit : Wits (S := P.S) P.R RG)
/-- The check, made from the side world. -/
def lower (B : Finder P RG α) : Asker RG (V P) P.St Unit (Proof (ops P)) α :=
  B.via fun | .inl c => call c | .inr s => Option.isSome <$> (wit s).via fun g => call (Ask.other g)
/-- The simulator for finders. It answers a check by said. -/
def served [Fintype (Pt P)] (ν : ℕ) (B : Finder P RG α) : Sim P RG α := Prod.fst <$> B.serve (fun
  | .inl c, l => simHost ν c l | .inr s, l => (fun r => (r.isSome, l)) <$> call (R := Replies P RG) (.inl (.said s))) []
/-- A claim on each attacker with q queries in d layers, h classical calls of the hashes and n requests. real, veiled and sim
give the chances beside real proofs, under the veil, and against the simulator. -/
def Foes (C : ∀ {P : Params} [Fintype P.St] {G : Type} {RG : G → Type} (_ : Foe P RG) (_real _veiled _sim : Finder P RG Prop → ℝ)
    (_plain _err : ℝ) (_q _d _h _n : ℕ), Prop) : Prop :=
  ∀ (P : Params) [Fintype (Pt P)] [Fintype P.St] (ν : ℕ) (G : Type) (RG : G → Type) [∀ g, Nonempty (RG g)] (E : Env G RG)
    (wit : Wits (S := P.S) P.R RG) (A : Foe P RG) (q d h n : ℕ), P.Ok → P.G.Exact → P.R.Graded (P.dm + 1) → 0 < ν → Math.Steady E →
    wit.Valid → (∀ s, Leaves (fun y => ∀ x ∈ y, x.1 ∘ .inl ≠ 0 ∧ x.1 ∘ .inl ≠ num 1) (wit s)) →
    A.Meets hashing (Law.Plain (fun c => !(c matches .prove ..)) · 1) q d h → Law.Calls (· matches .prove ..) (A.tree ()).skel n →
    let 𝓔 := Core.beside E (ideal P); let prover := proving wit (ops P).prove
    C A (fun B => 𝓔.Pr ((lower wit B).via prover)) (fun B => 𝓔.Pr ((veiled (lower wit B)).via prover))
      (fun B => 𝓔.Pr ((served ν B).via (replies wit))) (𝓔.Pr ((A.shadow ()).via prover))
      (quantumErr P ν n (Core.work q d (h + n * npHide P : ℕ))) q d h n
/-- **With the spy.** -/
def Unveils : Prop := Foes fun A _ _ sim plain err _ d _ _ =>
  |plain - sim (guarded (A.shadow ()))| ≤ √((4 * d + 1) * (sim (spy A >>= named) + err)) + err
/-- **With the seeker.** -/
def Measures : Prop := Foes fun A _ _ sim plain err _ d h _ => |plain - sim (guarded (A.shadow ()))| ≤
  2 * d * √(sim (seeker A true d >>= named) + err) + h * (sim (seeker A false h >>= named) + err) + err
/-- **With the damped finder,** where answers are added by XOR. -/
def Damps : Prop := Foes fun A real veiled sim plain err _ d _ _ => ∀ J : ℕ, (∀ v : A.S.V, v + v = 0) → Real.log d ≤ J →
  |plain - veiled (guarded (A.shadow ()))| ≤ (2 + Real.log d) * √(real (damper A d J)) ∧
  |plain - sim (guarded (A.shadow ()))| ≤ (2 + Real.log d) * √(real (damper A d J)) + err
/-- The spy and the seeker keep A's queries of the hashes and its requests. The spy makes 2 q checks in 2 d layers, and at
most h + n classical ones. The seeker checks requests alone. -/
def FinderCounts : Prop := Foes fun {P} _ {G} _ A _ _ _ _ _ q d h n =>
  let a : Chk P G → Bool := fun c => !(c matches .inl (.prove ..)); let o : Chk P G → Bool := Sum.elim hashing fun _ => false
  let m : Chk P G → Bool := (· matches .inl (.prove ..))
  (Qrom.Counted a o 1 q d h (spy A) ∧ Qrom.Counted a Sum.isRight 1 (2 * q) (2 * d) (h + n) (spy A) ∧ Law.Calls m (spy A) n) ∧
  ∀ b k, Qrom.Counted a o 1 q d h (seeker A b k) ∧ Law.Calls Sum.isRight (seeker A b k) n ∧ Law.Calls m (seeker A b k) n
/-- The verdict holds just for an early salt of a statement with a witness, and the spy wins if its attacker starts with one. -/
def FinderPins : Prop := ∀ (P : Params) [Fintype P.St] (G : Type) (RG : G → Type) (g : (c : Chk P G) → Checked P RG c) (s : P.St),
  let c : Asked P G := .hash (.inl (.salt s))
  (∀ L, fixed g (named (some ({c}, L))) = .pure (s ∉ L ∧ g (.inr s) = true)) ∧ fixed g (named none) = .pure False ∧
  ∀ (A : Foe P RG) k, A.tree () = .ask c k → g (.inr s) = true → fixed g (spy A >>= named) = .pure True
end Vrf.Vole.Cipher
