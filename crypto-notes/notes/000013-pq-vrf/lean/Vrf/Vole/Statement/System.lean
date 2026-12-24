import Vrf.Vole.Statement.Modes
/-! # The simulator, the extractor, and the proof as a system of Vrf.Nizk -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type}

/-- The verifier's labels. -/
def Ops.labels (O : Ops R Z V) (σ : O.Salt) (π : Proof O) : Prog Z V (S.E → Bits S.Label) := do
  let c := π.later.c
  let some s ← O.T.regrow σ c π.opening | pure 0
  let t : S.Tapes := (fun t i j => t ⟨i, j⟩) <| ← allD fun x : Σ i, Idx (S.n i) =>
    if x.2 = part c x.1 then pure (π.hidden x.1, 0, 0) else O.leaf σ x.1 x.2 (s x.1 x.2)
  pure (label (corrected (rows s t c) π.fix c))
/-- What a form adds for its simulator and its extractor. A plan holds the answers to all counters, drawn first, and
`found` is the counter that the prover would take. `guess` reads a query as guesses at the cut witness of a proof, given
a note such as the verifier's labels. `seed` looks up a leaf in a list of queries by its commitment. -/
structure Faker (O : Ops R Z V) where
  (Plan Note : Type) (plan : PMF Plan) (found : Plan → Option (Fin O.C.counters × S.Chal))
  install : Plan → O.C.D → (z : Z) → Option (V z)
  opening : S.Chal → PMF O.T.Open
  /-- What the extractor reads at a point that is not in its list. -/
  blank : (z : Z) → V z
  note : O.Salt → Proof O → Prog Z V Note
  guess : O.Salt → Proof O → Note → (Σ z, V z) → List (Bits S.Label)
  seed : Nizk.Log V → O.Salt → (i : Fin S.τ) → Idx (S.n i) → S.Com → Option (S.Seed × S.Tape i)
/-- The chance that no counter serves. -/
def Faker.stuck {O : Ops R Z V} (F : Faker O) : ℝ := (F.plan.toOuterMeasure {p | F.found p = none}).toReal
/-- A relation on top of the constraints. The prover turns its witness into a committed string and further messages, the
simulator makes such messages with no witness, and `read` turns a string back into a witness. -/
structure Outer (R : Rel S.K S.Wit S.Pad) (St W K : Type) where
  (st : St → R.St) (rel : St → W → Prop) (wit : St → W → PMF (Bits S.Wit × R.Say)) (fake : St → PMF R.Say)
  (secret : W → K) (proj : Bits S.Label → Option K)
  read : St → R.M0 → R.Ch → R.Msg → (Fin R.more → R.Msg) → Bits S.Wit → Option W
  /-- A statement may come late, inside the answer to the first challenge, and the verifier checks that it is there. -/
  fits : St → R.Msg → Prop := fun _ _ => True
/-- The statement carries the further messages, and the simulator uses them at its own pads and challenges. -/
def Outer.leak (R : Rel S.K S.Wit S.Pad) : Outer R (R.St × R.Say) (Bits S.Wit) (Bits S.Label) :=
  ⟨Prod.fst, R.Holds, fun x w => pure (w, x.2), fun x => pure x.2, S.cut, some, fun _ _ _ _ _ w => some w, fun _ _ => True⟩
/-- Fixed messages, as in the plain case. -/
def Outer.fixed (R : Rel S.K S.Wit S.Pad) (a : R.Say) : Outer R R.St (Bits S.Wit) (Bits S.Label) :=
  ⟨id, fun s => R.Holds (s, a), fun _ w => pure (w, a), fun _ => pure a, S.cut, some, fun _ _ _ _ _ w => some w, fun _ _ => True⟩
/-- The same, for witnesses whose cut string is not zero. With zero the two labels of a product are equal, and nothing is hidden. -/
def Outer.hiding {St W K : Type} (U : Outer R St W K) : Outer R St W K :=
  { U with rel := fun s w => U.rel s w ∧ ∀ y ∈ (U.wit s w).support, Nonempty S.E → S.cut y.1 ≠ 0 }
/-- Honest strings meet the constraints. -/
def Outer.Honest {St W K : Type} (U : Outer R St W K) : Prop :=
  ∀ s w, U.rel s w → ∀ y ∈ (U.wit s w).support, R.Holds (U.st s, y.2) y.1
/-- A string that does not fail gives a witness. -/
def Outer.Reads {St W K : Type} (U : Outer R St W K) {ε : ℝ} (D : R.Doom ε) : Prop :=
  ∀ s m c a l w u, U.fits s a → ¬ D.Fails (U.st s) m c a (up w u) → ∃ w' ∈ U.read s m c a l w, U.rel s w'
/-- A statement with no witness is false. -/
def Outer.Dooms {St W K : Type} (U : Outer R St W K) {ε : ℝ} (D : R.Doom ε) : Prop :=
  ∀ s, (¬ ∃ w, U.rel s w) → ∀ m a, U.fits s a → D.False (U.st s) m a
/-- The prover's and the simulator's messages carry the statement. -/
def Outer.Carries {St W K : Type} (U : Outer R St W K) : Prop :=
  (∀ s w, ∀ y ∈ (U.wit s w).support, ∀ u c, U.fits s (y.2.2 u [c])) ∧ ∀ s, ∀ y ∈ (U.fake s).support, ∀ u c, U.fits s (y.2 u [c])

namespace Ops
variable (O : Ops R Z V) (F : Faker O)
structure Made where
  (σ : O.Salt) (π : Proof O) (note : F.Note) (h : O.C.D) (plan : F.Plan)
/-- Random strings for all that is sent, uniform pads, and the verifier's own steps to find the last digest. -/
def fake (x : R.St × R.Say) : Prog Z V (Option (O.Made F)) := do
  let (s, m0, tell) := x
  let sent ← O.nonce
  let σ ← O.salt s sent
  let plan ← sample F.plan
  let some (i, c) := F.found plan | pure none
  let o ← sample (F.opening c)
  let fix ← sample (unif S.Fix); let garbled ← sample (unif (S.E → Bits S.Mask)); let hidden ← sample (unif (Fin S.τ → S.Com))
  let α ← sample (unif (Fin S.ln → S.K)); let a ← sample (unif (Fin S.dm → S.K)); let pads ← sample (unif (S.Pad → S.K))
  let say := tell pads
  let π (m1 msgs) : Proof O := ⟨sent, fix, garbled, o, hidden, m0, α, m1, msgs, a, c, i⟩
  let π₀ := π (say []) fun _ => say []
  let some (f, q) ← O.recover σ π₀ | pure none
  let h ← O.C.first s σ f m0
  let (M, c₁) ← O.C.one h
  let h ← O.C.second h α (R.beta s m0 M α q (S.lift c)) (say [c₁])
  let (h, l) ← O.C.rounds R.more (fun _ => say) h [(c₁, say [c₁])]
  let χ ← O.C.chi h
  let h ← O.C.third h a (Rel.const (R.batch s m0 l χ) a q (S.lift c))
  let π₁ := π (say [c₁]) fun r => say ((l.map Prod.fst).drop (R.more - 1 - r))
  pure (some ⟨σ, π₁, ← F.note σ π₁, h, plan⟩)
/-- The string of group i: the sum of its leaves' strings and its correction, if the list holds all its leaves. -/
def candidate (L : Nizk.Log V) (σ : O.Salt) (f : S.First) (i : {i // S.lead i}) : Option (Bits S.Wit) :=
  if h : ∀ j, (F.seed L σ i j (f.1 i j)).isSome then
    some (∑ j, Sum.elim (S.head ((F.seed L σ i j _).get (h j)).1) ((F.seed L σ i j _).get (h j)).2.2.1 +
      Sum.elim (0 : Bits S.Head) (f.2.1.1 i))
  else none
/-- The first challenge with the strings of all groups, for the first message that the verifier's queries in the list give. -/
def candidates (L : Nizk.Log V) (s : R.St) (π : Proof O) : List (R.Ch × Bits S.Wit) :=
  let g := fun z => (L.dlookup z).getD (F.blank z)
  let σ := val g (O.salt s π.sent)
  (val g (O.recover σ π)).elim [] fun y =>
    (Finset.univ.toList.filterMap (O.candidate F L σ y.1)).map ((val g (O.C.first s σ y.1 π.later.m0 >>= O.C.one)).2, ·)
/-- The system. With `once`, a statement that comes again gets the same proof. A query stands for at most t guesses. -/
def system {St W K : Type} (U : Outer R St W K) (once : Prop) (t : ℕ) : Nizk.System U.rel V (Proof O) K where
  prove s w := do let y ← sample (U.wit s w); O.prove (U.st s, y.2) y.1
  verify s π := if U.fits s π.later.m1 then O.verify (U.st s) π else pure false
  once := once
  same s s' := s = s' ∨ U.st s = U.st s' ∧ (once ∨ ∃ a, U.fits s a ∧ U.fits s' a)
  σ := List (St × Option (O.Made F))
  start := []
  set l z := l.findSome? fun y => y.2.bind fun m => F.install m.plan m.h z
  simulate s l := match l.find? fun y => decide (once ∧ U.st y.1 = U.st s) with
    | some y => pure (y.2.map (·.π), l)
    | none => do let m ← O.fake F (U.st s, ← sample (U.fake s)); pure (m.map (·.π), (s, m) :: l)
  secret := U.secret
  guess l z := (l.flatMap fun y => y.2.elim [] fun m => ((F.guess m.σ m.π m.note z).filterMap U.proj).map (y.1, ·)).take t
  extract L s π := ((O.candidates F L (U.st s) π).filterMap fun y => U.read s π.later.m0 y.1 π.later.m1 π.later.msgs y.2).find? (U.rel s)
end Ops

/-! ## Hashed forms -/
section Hashed
variable {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa co}
/-- `d` names the digest or transcript among the points, `short` says that an opening fits, and `path` reads the
queries for nodes and leaves as guesses. -/
def hashedFaker (d : C.D → X.D) (n : C.counters = X.counters) (short : S.Chal → Prop) (opening : S.Chal → PMF T.Open)
    (path : X.Salt → T.Open → S.Chal → Pt R X → List (Bits S.Label)) : Faker (hashed T e C sa co) where
  Plan := Fin X.counters → Fin X.den × S.Chal
  Note := S.E → Bits S.Label
  note := Ops.labels _
  plan := unif _
  found p := ((List.finRange _).find? fun i => decide ((p i).1.val < X.num ∧ (p i).2 ≠ 0 ∧ short (p i).2)).map
    fun i => (i.cast n.symm, (p i).2)
  install p h
    | .grind h' i => if h' = d h then some (p i).1 else none
    | .delta h' i => if h' = d h then some (p i).2 else none
    | _ => none
  opening := opening
  blank _ := Classical.arbitrary _
  guess σ π l z := match z.1 with
    | .coins _ σ' δ => if σ' = σ ∧ co matches .derived _ then [δ] else []
    | .label σ' _ k x => if σ' = σ then [x + l k] else []
    | z => path σ π.opening π.later.c z
  seed L σ i j c := L.findSome? fun
    | ⟨.leaf σ' i' j' s, t⟩ => if h : i' = i then
        if σ' = σ ∧ HEq j' j ∧ t.1 = c then some (s, h ▸ t) else none else none
    | _ => none
end Hashed
section Forms
variable (G : Gadget) {Head Tail Pad Seed Com : Type} [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Seed] [Fintype Com]
  [Inhabited Seed] [Inhabited Com] {dm ln : ℕ} (z : Sizes)
/-- The sum of the first k siblings in tree i. A hidden node is δ plus such a sum. -/
def above (o : G.Pos → Bits Head) (i : Fin G.τ) (k : ℕ) : Bits Head := ∑ t : Fin (G.n i + 1) with t.val < k, o ⟨i, t⟩
def leanFaker {R : Rel G.K (Head ⊕ Tail) Pad} (C : (leanSpace G Head Tail Pad Com dm ln z).Chain R) (d : C.D → z.D)
    (n : C.counters = z.counters) (sa co) : Faker (leanOps G z C sa co) :=
  hashedFaker d n (fun _ => True) (fun _ => unif (G.Pos → Bits Head)) fun σ o c => fun
    | .node σ' ⟨i, t, p⟩ s => if σ' = σ ∧ ∀ k, p k = part c i (k.castLE (Nat.succ_le_succ t.2.le)) then [s + above G o i (t + 1)] else []
    | .leaf σ' i j s => if σ' = σ ∧ j = part c i then [s + above G o i (G.n i + 1)] else []
    | _ => []
def wholeFaker [Nonempty Seed] {P : Type} (t : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) (cap : ℕ) {R : Rel G.K (Empty ⊕ Tail) Pad}
    (C : (wholeSpace G Tail Pad Seed Com dm ln z P).Chain R) (d : C.D → z.D) (n : C.counters = z.counters) (sa co) :
    Faker (wholeOps G z t cap C sa co) :=
  let k := fun c : G.Chal => t.1.count (fun x => x.2 = part c x.1) + t.2.count fun x => x.2 = part c x.1
  hashedFaker d n (k · ≤ cap) (fun c => (unif (Fin (k c) → Seed)).map List.ofFn) fun _ _ _ _ => []
end Forms
end Vrf.Vole
