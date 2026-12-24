import PrunedLedger.RecursiveDesign
/-! Caches: facts, trails, sweeps, and the steps read, serve, bind, update. dc is the depth of the tree. -/
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat) (dc : Nat)
inductive Fact | zero | un (f0 f1 χ : Nat) | sv (f0 f1 ω : Nat) deriving DecidableEq
def Fact.calls : Fact → List Call | .zero => [] | .un a b c => [(.un, [a, b, c])] | .sv a b c => [(.sv, [a, b, c])]
def Fact.word : Fact → Nat | .zero => 0 | .un a b c => H .un [a, b, c] | .sv a b c => H .sv [a, b, c]
/-- ω_f of the trail over the words qs = q_f, q_{f+1}, … from the start ω -/
def trail (ω : Nat) : Nat → List Nat → Nat | _, [] => ω | f, q :: qs => H .svc [trail ω (f + 1) qs, q, f]
def trailCalls (ω : Nat) : Nat → List Nat → List Call
  | _, [] => [] | f, q :: qs => (.svc, [trail H ω (f + 1) qs, q, f]) :: trailCalls ω (f + 1) qs
/-- φ(χ, f) for f0 ≤ f < f1 -/
def nfs (χ f0 f1 : Nat) : List Nat := (List.range' f0 (f1 - f0)).map fun f => H .nf [χ, f]
def _root_.PrunedLedger.Read.calls (r : Read) : List Call := (.gap, [r.lo, r.hi]) :: climbCalls H .hn (H .gap [r.lo, r.hi]) r.π
abbrev Sweep (f0 e hist : Nat) (l : List (Nat × Read)) : Prop :=
  f0 + l.length = e ∧ ∀ x ∈ l.zipIdx f0, x.1.2.Ok T.P H x.1.1 x.2 hist
structure Cache where (lo an : Nat) (facts : List Fact) deriving DecidableEq
def Cache.args (c : Cache) : List Nat := [c.lo, c.an, tree (H .ct) dc (c.facts.map (·.word H))]
def Cache.calls (c : Cache) : List Call :=
  (.cr, c.args H dc) :: treeCalls H .ct dc (c.facts.map (·.word H)) ++ c.facts.flatMap (·.calls)
/-- a child cache, opened on its three words and on some facts by paths -/
structure Child where (lo an root : Nat) (use : List (Fact × Path)) deriving DecidableEq
def Child.facts (o : Child) : List Fact := o.use.map (·.1)
abbrev Child.Ok (outs : List Nat) (o : Child) : Prop := H .cr [o.lo, o.an, o.root] ∈ outs ∧
  ∀ x ∈ o.use, x.2.length = dc ∧ climb (H .ct) (x.1.word H) x.2 = o.root
def Child.calls (o : Child) : List Call :=
  (.cr, [o.lo, o.an, o.root]) :: o.use.flatMap fun x => x.1.calls ++ climbCalls H .ct (x.1.word H) x.2
/-- read and serve are one step, fact by fact: each fact has a sweep and, for sv, the start of its trail -/
inductive CStep
  | read (lo e rt hist sp : Nat) (ls : List Lift) (fs : List (Fact × Nat × List (Nat × Read)))
  | bind (o : Child) (fs : List (Fact × Nat))
  | update (new old : Child) (lo : Nat) (fs : List Fact) deriving DecidableEq
def CStep.cache : CStep → Cache
  | .read lo e rt hist sp _ fs => ⟨lo, H .an [e, rt, hist, sp], fs.map (·.1)⟩
  | .bind o fs => ⟨o.lo, o.an, fs.map (·.1)⟩
  | .update new _ lo fs => ⟨lo, new.an, fs⟩
def Swept (e hist : Nat) : Fact × Nat × List (Nat × Read) → Prop
  | (.zero, _) => True
  | (.un f0 f1 χ, _, l) => f1 = e ∧ Sweep T H f0 e hist l ∧ l.map (·.1) = nfs H χ f0 e
  | (.sv f0 f1 ω, st, l) => f1 = e ∧ Sweep T H f0 e hist l ∧ ω = trail H st f0 (l.map (·.1))
def Bound (o : Child) : Fact × Nat → Prop
  | (.un f0 f1 χ, st) => .sv f0 f1 (trail H st f0 (nfs H χ f0 f1)) ∈ o.facts | _ => False
def Joined (new old : Child) (x : Fact) : Prop := ∃ a ∈ old.facts, ∃ b ∈ new.facts, match a, b with
  | .un f0 f1 χ, .un g0 g1 χ' => χ = χ' ∧ g0 ≤ f1 ∧ x = .un f0 g1 χ | _, _ => False
def CStep.Ok (outs : List Nat) : CStep → Prop
  | .read lo e rt hist sp ls fs => Lifts T H lo ls (H .an [e, rt, hist, sp]) ∧ ∀ x ∈ fs, Swept T H e hist x
  | .bind o fs => o.Ok H dc outs ∧ ∀ x ∈ fs, x.1 = .zero ∨ x.1 ∈ o.facts ∨ Bound H o x
  | .update new old lo fs => new.Ok H dc outs ∧ old.Ok H dc outs ∧ (old.an = new.lo ∨ old.an = new.an) ∧
      (lo = new.an ∨ lo = old.lo) ∧ ∀ x ∈ fs, x = .zero ∨ x ∈ new.facts ∨ x ∈ old.facts ∨ Joined new old x
def Fact.more (st : Nat) (qs : List Nat) : Fact → List Call
  | .sv f0 _ _ => trailCalls H st f0 qs | _ => []
/-- the calls that must be clean; φ(χ, f) is not among them, since the prover chooses χ -/
def CStep.calls (s : CStep) : List Call := (s.cache H).calls H dc ++ match s with
  | .read _ e rt hist sp ls fs => (.an, [e, rt, hist, sp]) :: ls.flatMap (·.calls H) ++
      fs.flatMap fun x => x.1.more H x.2.1 (x.2.2.map (·.1)) ++ x.2.2.flatMap (·.2.calls H)
  | .bind o fs => o.calls H ++ fs.flatMap fun x => match x.1 with
      | .un f0 f1 χ => trailCalls H x.2 f0 (nfs H χ f0 f1) | _ => []
  | .update new old _ _ => new.calls H ++ old.calls H
def Fact.swept : Fact → List Call
  | .un f0 f1 χ => (List.range' f0 (f1 - f0)).map fun f => (.nf, [χ, f]) | _ => []
/-- the values φ(χ, f) that a step evaluates -/
def CStep.swept : CStep → List Call
  | .read _ _ _ _ _ _ fs => fs.flatMap (·.1.swept) | .bind _ fs => fs.flatMap (·.1.swept) | .update .. => []
/-- the meaning of a fact on a chain; the calls of the trail lie in D -/
def Fact.Holds (D : List Call) (ch : Chain) : Fact → Prop
  | .zero => True
  | .un f0 f1 χ => ∀ f, f0 ≤ f → f < f1 → H .nf [χ, f] ∉ F T.P ch f
  | .sv f0 f1 ω => ∃ st qs, f0 + qs.length = f1 ∧ ω = trail H st f0 qs ∧ trailCalls H st f0 qs ⊆ D ∧
      ∀ x ∈ qs.zipIdx f0, x.1 ∉ F T.P ch x.2
def OnChain (ch : Chain) (a : Nat) : Prop := ∃ ℓ ≤ ch.length, a = an T H ch ℓ
/-- soundness of one cache -/
def Cache.Sound (D : List Call) (ch : Chain) (c : Cache) : Prop :=
  OnChain T H ch c.an → (c.lo = 0 ∨ OnChain T H ch c.lo) ∧ ∀ x ∈ c.facts, x.Holds T H D ch
end PrunedLedger.M
