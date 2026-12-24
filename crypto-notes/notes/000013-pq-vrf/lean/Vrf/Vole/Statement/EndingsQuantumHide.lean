import Vrf.Vole.Statement.EndingsQuantum
import Vrf.Vole.Statement.QuantumDerived
/-! # Zero knowledge against quantum queries, for each ending

The claims of Statement/QuantumHide.lean and Statement/QuantumDerived.lean with the prover and the simulator of an ending. The
bounds are the same, at the chance that no counter of the ending serves. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Nizk Qrom Quantum
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa co}

namespace Ending
variable (μ : Ending X)
/-- The prover of the ending, under the key κ for its coins. -/
def rekeyed (κ : X.Key) (x : R.St × R.Say) (w : Bits S.Wit) : Run X R (Option (Proof (hashed T e C sa co))) :=
  Option.map (fun π => ⟨π.sent, π.fix, π.garbled, π.opening, π.hidden, π.later⟩) <$> μ.prove (hashed T e C sa (co.rekey κ)) x w
/-- The gap between that prover, with a uniform key for each user, and the simulator, is at most ε. -/
def QHides (F : Faker (hashed T e C sa co)) (more : (hashed T e C sa co).Tells F) (one : Bool) (ε : (stuck W n W' : ℝ) → ℝ) : Prop :=
  ∀ (G U : Type) [Fintype U] (RG : G → Type) (E : Env G RG) (wit : Wits R RG) (owner : R.St → U)
    (p : Asker RG Pt.Ans R.St Unit (Proof (hashed T e C sa co)) Prop) (j q d h n : ℕ),
    Math.Steady E → wit.Valid → Plays j q d h n p → (one → j ≤ 1) →
    |(rom E Pt.law).Pr (do let κ ← sample (unif (U → X.Key)); p.via (proving wit fun x => μ.rekeyed (κ (owner x.1)) x)) -
      (rom E Pt.law).Pr (((hashedTells F more).simulate co.once p).via wit.answer)| ≤
      ε F.stuck (Core.work (j * q) d h) n (Core.work q d (h + n + 1))
end Ending
/-- The simulators on a running transcript take the first counter that is valid for the ending. -/
def LeanForm.runFakerAt (F : LeanForm) (μ : Ending F.X) (e) : Faker (F.runsAt μ e) :=
  let A := leanFaker F.G F.z (μ.running (S := F.S) F.R e) e rfl F.sa F.co
  { A with found := μ.found (fun _ => True) A.found }
def Whole.runFakerAt (F : Whole) (μ : Ending F.X) (e) : Faker (F.runsAt μ e) :=
  let A := wholeFaker F.G F.z F.tree F.cap (μ.running (S := F.S) F.R e) e rfl F.sa F.co
  { A with found := μ.found (Fits F.G F.tree F.cap) A.found }
/-- On one tree the simulator guesses at labels alone. -/
def Ops.Tells.none {Z : Type} {V : Z → Type} {O : Ops R Z V} (F : Faker O) : O.Tells F := ⟨fun _ _ => .none, fun _ _ _ => .none⟩

/-- The plain ending gives the game and the simulators of Statement/QuantumHide.lean. All endings but `one` have its prover. -/
def EndPlainHides : Prop :=
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) e C sa co
    (F : Faker (hashed T e C sa co)) more one ε (μ : Ending X), ¬ μ matches .one .. → (μ.QHides F more one ε ↔ QHides F more one (ε F.stuck))) ∧
  (∀ (F : LeanForm) e, F.runFakerAt .plain e = leanFaker F.G F.z (running (S := F.S) F.R F.X e) e rfl F.sa F.co ∧ F.fakerAt .plain = F.faker) ∧
  ∀ (F : Whole) e, F.runFakerAt .plain e = wholeFaker F.G F.z F.tree F.cap (running (S := F.S) F.R F.X e) e rfl F.sa F.co ∧
    F.fakerAt .plain = F.faker
/-- On a running transcript the simulators give up with the same chance. -/
def EndRunStuck : Prop := (∀ (F : LeanForm) μ e, (F.runFakerAt μ e).stuck = (F.fakerAt μ).stuck) ∧
  ∀ (F : Whole) μ e, (F.runFakerAt μ e).stuck = (F.fakerAt μ).stuck
/-- With the test of GrindsOnce, 2^32 counters, b ≥ 109 and degree at most 9, that chance is below 2^-1300. -/
def OnceStuck : Prop := ∀ (F : LeanForm) (μ : Ending F.X) (b d : ℕ), ¬ μ matches .one .. → 109 ≤ b → b ≤ 128 → 0 < d → d ≤ 9 →
  card F.G.Chal = 2 ^ b → F.z.counters = 2 ^ 32 → F.z.num = 2 ^ (b - 64) / d * 2 ^ b → F.z.den = 2 ^ (64 + b) →
  (F.fakerAt μ).stuck ≤ 1 / 2 ^ 1300
/-- **Hash trees.** Each hash takes the statement, and the transcript runs. -/
def WholeEndRuns : Prop := ∀ (F : Whole) (μ : Ending F.X) e, F.Fine → μ.Ok (S := F.S) F.R → F.sa matches .direct _ →
  μ.QHides (S := F.S) (F.runFakerAt μ e) (.none _) false fun stuck W n W' =>
    √(W * (max (1 / card F.Seed : ℝ) (1 / card F.Com ^ F.G.τ) + stuck)) + 2 * (n * stuck + meet F.sa F.co n W') + √(W * F.co.load)
/-- The same for correlated trees. -/
def LeanEndRuns : Prop := ∀ (F : LeanForm) (μ : Ending F.X) e, F.Fine → μ.Ok (S := F.S) F.R → F.sa matches .direct _ →
  μ.QHides (S := F.S) (F.runFakerAt μ e) (F.tells _ _) false fun stuck W n W' =>
    √(W * (max (1 / 2 ^ card F.Head : ℝ) (1 / card F.Com ^ F.G.τ) + stuck)) + 2 * (n * stuck + meet F.sa F.co n W') + √(W * F.co.load)
/-- **Correlated hash trees**, with any salt, and **with digests**. -/
def LeanEndSalted : Prop := ∀ (F : LeanForm) (μ : Ending F.X) (B : ℕ), F.Fine → μ.Ok (S := F.S) F.R → F.z.covers →
  2 ^ card F.Head ≤ card F.Com →
  let ε := fun stuck W n W' => salted (2 ^ card F.Head) (F.spread B) (F.fibre B) F.co.load stuck W n (meet F.sa F.co n W')
  (∀ e, μ.QHides (S := F.S) (F.runFakerAt μ e) (F.tells _ _) true ε) ∧
  μ.QHides (S := F.S) (F.fakerAt μ) (F.tells _ _) true fun stuck W n W' => ε stuck W n W' + chained (F.R.more + 3) (card F.z.D) W n
/-- One hash tree, with any salt and with digests. -/
def WholeEndSalted : Prop := ∀ (F : Whole) (μ : Ending F.X), F.Fine → μ.Ok (S := F.S) F.R →
  let ε := fun stuck W n W' => salted (card F.Seed) (16 / card F.Seed ^ 2) F.classes F.co.load stuck W n (meet F.sa F.co n W')
  (∀ e, μ.QHides (S := F.S) (F.runFakerAt μ e) (.none _) true ε) ∧
  μ.QHides (S := F.S) (F.fakerAt μ) (.none _) true fun stuck W n W' => ε stuck W n W' + chained (F.R.more + 3) (card F.z.D) W n
/-- The simulator makes at most nv hash calls for a request, on both chains. -/
def EndKeepCalls : Prop :=
  (∀ (F : LeanForm) μ x, Law.Calls Qrom.all ((F.opsAt μ).keep (F.fakerAt μ) x) (nv F.S F.R) ∧
    ∀ e, Law.Calls Qrom.all ((F.runsAt μ e).keep (F.runFakerAt μ e) x) (nv F.S F.R)) ∧
  ∀ (F : Whole) μ x, Law.Calls Qrom.all ((F.opsAt μ).keep (F.fakerAt μ) x) (nv F.S F.R) ∧
    ∀ e, Law.Calls Qrom.all ((F.runsAt μ e).keep (F.runFakerAt μ e) x) (nv F.S F.R)
/-- **Derived coins.** With the ending `two` this is lean.py at degree 2. -/
def LeanEndDerived : Prop := ∀ (F : LeanForm) (μ : Ending F.X) [Fintype F.R.St] (r : F.z.Sent) (G : Type) (RG : G → Type) (E : Env G RG)
  (wit : Wits (S := F.S) F.R RG) (A : Attacker Unit (Ask G (Pt (S := F.S) F.R F.X) F.R.St Unit) (Ask.Reply RG Pt.Ans (Proof (F.opsAt μ))) Prop)
  (q d h n : ℕ) (M : ℝ), μ.Ok (S := F.S) F.R →
  F.G.Exact → F.R.Graded (F.dm + 1) → Finite (Pt (S := F.S) F.R F.X) → F.co = .derived r → F.sa = .hashed →
  0 < M → M ≤ card F.z.Salt → M ≤ card F.z.D → Math.Steady E → wit.Valid →
  A.Meets (· matches .hash _) (Law.Plain (fun c => !(c matches .prove ..)) · 1) q d h →
  Law.Calls (· matches .prove ..) (A.tree ()).skel n →
  let sim (p : Asker RG (Pt.Ans (S := F.S) (R := F.R) (X := F.X)) F.R.St Unit (Proof (F.opsAt μ)) Prop) :=
    (rom E Pt.law).Pr ((resalted (hashedTells (F.fakerAt μ) (F.tells _ (F.fakerAt μ))) r p).via wit.answer)
  let found := sim (finder wit (Pt.salt · r) A)
  let J : ℝ := 4 * F.R.more + 14
  let x := 2 * J * √(q * d * n / M); let e := J * (h * n / M + n ^ 2 / M) + 2 * n * (F.fakerAt μ).stuck
  |(rom E Pt.law).Pr ((A.shadow ()).via (proving wit (μ.prove (S := F.S) (F.opsAt μ)))) - sim (A.shadow ())| ≤
    √(4 * d + 1) * (√(found + e) + x) + x + e
end Vrf.Vole
