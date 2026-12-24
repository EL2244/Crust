import LinkStatement.HashSignature
import LinkStatement.FileImage
/-! From the circuits' constraints to Safe, at the real parameters and with exact set tests.
CLAIM. Take a registry reg of circuits that passes the check, and a chained list of tables that an extractor hands over. Then each signature that a table
names is Signed. And either there is a collision among the calls that the validator, the devices and the tables' own blocks make (Twin, Clash, Cross, Pair),
or there is a derivation on such calls alone, and Safe's claims hold. Slip is not an exception here. P is any program, and no probability or time is bounded.
SCOPE. (1) Extraction is the hypothesis: one list meets Proved, with a table under the header's digest of each accepted proof, and the words that a slot
hands on are the public words of a table further down. This is a condition on the list, which arbitrary tables need not meet (Hands only names columns), and
no kernel run exhibits it on files that pass (Hollow does on a file with no row). The verifier, fold, accumulator, decider, shape words, masks and wrap are what should justify it. They are not modeled, so a file
without their constraints can still pass, and pass does not test that a slot holds a verifier. No statement uses the fact that listed ids are lines of one
shape. Ranks are flat, so depth is unbounded. hs is tied to no byte of a proof, and a table is any that satisfies the constraints, tied to no commitment.
Tables and collisions exist by counting, so the claim has content only for lists that a program made.
(2) The signer is that of Scheme, scheme 1 only. Every mined tree of proofs ends in its circuit, so no tree with another signer is covered. Scheme is an
implication, so vf may accept more. Forge on a signature that a table names comes with Signed: a string that verify accepts on that table's own calls (no
program for it is named, and collisions among these calls count as Forge). On a transparent input it means only that vf passed. Modes that sign nothing
carry a public filler key, which must not be listed as safe.
(3) pass is a parameter of the statement, and a check that refused every file would meet it; the theorem whole proves it for thePass. That pass accepts a
given reg is found by running it. That reg holds every line under the key (a prover picks the line), that the key is the digest of these files, and that pass
reads cmp on constants only are not proved. Columns and slots are given, not derived. That a header's key and id are the branch's is the validator's test,
outside this model.
(4) Framed calls are one fixed program, so Rare does not apply. D is only shown to exist, on calls already met, with no bound on its size. No constraint
frames txid, m, prf, be or the other calls outside circuits, so the part on which single spending rests is taken from the model. Claims on other logs
(Unblocked, Keys, Coined, Free, One, Screens) do not follow as they stand.
(5) One reg serves the whole chain. Completeness of the circuits is outside. -/
namespace PrimeDesign.CircuitLink
/-- A line: id, image words, columns, slots. -/
structure Line where (id : K) (w : Nat → Nat) (kid out : List Nat) (sig : List (Nat × Nat)) (ps : List Port)
def Line.f (x : Line) : File := image x.w x.kid x.out x.sig
variable (z : Cf) (M : Bool → Mats) (reg : List Line)
/-- THE HYPOTHESIS, on the list handed over: each table meets a line's rows and matrices; what a slot hands on is the public part of a table further down. -/
def Proved : List Entry → Prop
  | [] => True
  | n :: l => (∃ x ∈ reg, n = ⟨⟨x.f, n.y⟩, x.id, x.ps⟩) ∧ RowsMats M n.y n.f ∧
    (∀ p ∈ n.ps, n.Hands z p → n.hand p ∈ l.map (·.pub)) ∧ Proved l
/-- hs: the headers that validators hash. L: all that validator, devices, names, constants log; the signatures named; the stamps' roots. -/
def Whole (pass : Arx → (Nat → W) → HashSigner.Par → (Bool → Mats) → List Line → Bool) : Prop := Apart ∧ ∀ P cv S M reg E es hs acc bs N r,
  let z : Cf := ⟨P.cmp, cv⟩; let ns := es.map (·.toNode)
  pass P cv S M reg → Frames z E → HashSigner.Scheme P.full S E → (world cf (histFile cf) acc bs [] N).run E = some r → Proved z M reg es →
  (∀ s ∈ r.owed, ∀ t ∈ mined bs, ∀ q ∈ t.2.stamp, acc s.1 s.2 q.proof →
    ∃ l ∈ hs, l.length = 172 ∧ wd l 6 = swap (E.H (.hd, [15, s.1, s.2])) ∧ (hdr z l).2 ∈ es.map (wd ·.pub 1)) →
  let L := (world cf (histFile cf) acc bs [] N).log E ++ fixed.log E ++ (ns.flatMap (·.sigs)).map (fun p => .sig 1 p.1 p.2) ++
    r.owed.map fun s => .call (.hd, [15, s.1, s.2])
  (∀ n ∈ ns, HashSigner.Signed P.full S n) ∧ (Twin z es hs ∨ Clash z ns L ∨ Cross z E ns L ∨ Pair E L ∨
  (∃ D g, let w := world cf (histFile cf) acc bs D N
    w.run E = some { r with got := g } ∧ Extracted { r with got := g } acc bs ∧ Over z ns L (w.log E) ∧ ¬ Pair E (w.log E)) ∧
  ∃ L' B, Over z ns L L' ∧ Funds cf E L' r B ∧ Kept cf E r B ∧ (Forge L r N.safe ∨ Auth cf E L' r N.safe B))
end PrimeDesign.CircuitLink
