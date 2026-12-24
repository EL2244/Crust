import Vrf.Vole.QuantumHide.Main
import Vrf.Vole.QuantumHide.CipherLifts
import Vrf.Vole.QuantumHide.CipherDigests
/-! # Pins for zero knowledge against quantum queries: premises, counts and the claims for each ending, written out -/
noncomputable section
namespace Vrf.Vole.QHide
open Classical Common Gadget Shape Fintype Nizk Qrom Quantum
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z G α : Type} {V : Z → Type} {RG : G → Type}

/-- Witnesses may read the side world, and players have queries, layers, classical calls and requests. -/
theorem classesSpelled {St P : Type} (wit : Wits R RG) (p : Asker RG V St Unit P α) (j q d h n : ℕ) :
    (wit.Valid ↔ ∀ s, NoDraw (wit s) ∧ Leaves (fun y => ∀ x ∈ y, R.Holds (s, x.2) x.1 ∧ (Nonempty S.E → S.cut x.1 ≠ 0)) (wit s)) ∧
    (Plays j q d h n p ↔ Counted (fun c => !(c matches .prove ..)) (· matches .hash _) j q d h p ∧ Law.Calls (· matches .prove ..) p n) :=
  ⟨.rfl, by rw [Plays]; congr! 3⟩
/-- The simulator tests no more often than the player hashes, asks for messages once a request, and adds k hashes a request. -/
theorem liftsSpelled [∀ z, Nonempty (V z)] [∀ g, Nonempty (RG g)] (O : Ops R Z V) (F : Faker O) (T : O.Tells F) once
    (p : Asker RG V R.St Unit (Proof O) α) (j q d h n k : ℕ) (hp : Plays j q d h n p) (hk : ∀ x, Law.Calls Qrom.all (O.keep F x) k) :
    let a := fun c : Probe G Z R.St (Bits S.Label) => !(c matches .said _)
    Counted a (· matches .test ..) j q d h (T.simulate once p) ∧ Law.Calls (· matches .said _) (T.simulate once p) n ∧
      Counted a (· matches .hash _) j q d (h + n * k) (T.simulate once p) :=
  have l := lifts S R Z G α V RG O F T once p j q d h n k hp
  ⟨by convert l.2.1 using 2 <;> (rename_i c; cases c <;> rfl), by convert l.2.2.1 using 2,
    by convert l.2.2.2 hk using 2 <;> (rename_i c; cases c <;> rfl)⟩
/-- The same for the simulator that draws salts. -/
theorem anewSpelled {X : Space (S := S)} [∀ g, Nonempty (RG g)] {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa co}
    (F : Faker (hashed T e C sa co)) (A : (hashed T e C sa co).Tells F) r
    (p : Asker RG (Pt.Ans (R := R) (X := X)) R.St Unit (Proof (hashed T e C sa co)) α) (j q d h n k : ℕ) (hp : Plays j q d h n p)
    (hk : ∀ x σ, Law.Calls Qrom.all ((hashed T e C sa co).keepAt F x r σ) k) :
    let a := fun c : Probe G (Pt R X) R.St (Bits S.Label) => !(c matches .said _)
    Counted a (· matches .test ..) j q d h (resalted A r p) ∧ Law.Calls (· matches .said _) (resalted A r p) n ∧
      Counted a (· matches .hash _) j q d (h + n * k) (resalted A r p) :=
  have l := anewLifts S R X G α RG T e C sa co F A r p j q d h n k hp
  ⟨by convert l.1 using 2 <;> (rename_i c; cases c <;> rfl), by convert l.2.1 using 2; rename_i c; cases c <;> rfl,
    by convert l.2.2 hk using 2 <;> (rename_i c; cases c <;> rfl)⟩
/-- The finder has the attacker's q, d, h and n. -/
theorem finderSpelled {P : Type} [Fintype R.St] [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] (wit : Wits R RG) (point : R.St → Z)
    (A : Attacker Unit (Ask G Z R.St Unit) (Ask.Reply RG V P) Prop) (q d h n : ℕ)
    (hA : A.Meets (· matches .hash _) (Law.Plain (fun c => !(c matches .prove ..)) · 1) q d h)
    (hn : Law.Calls (· matches .prove ..) (A.tree ()).skel n) : Plays 1 q d h n (finder wit point A) :=
  finderPlays S R G Z P RG V wit point A q d h n
    (by convert hA using 4 <;> (rename_i c; cases c <;> rfl)) (by convert hn using 2; rename_i c; cases c <;> rfl)
/-- The bound on derived coins, for each ending. -/
theorem derivedSpelled (F : LeanForm) (μ : Ending F.X) [Fintype F.R.St] (r : F.z.Sent) (E : Env G RG) (wit : Wits (S := F.S) F.R RG)
    (A : Attacker Unit (Ask G (Pt (S := F.S) F.R F.X) F.R.St Unit) (Ask.Reply RG Pt.Ans (Proof (F.opsAt μ))) Prop) (q d h n : ℕ) (M : ℝ)
    (ok : μ.Ok (S := F.S) F.R) (ex : F.G.Exact) (gr : F.R.Graded (F.dm + 1)) (fin : Finite (Pt (S := F.S) F.R F.X)) (co : F.co = .derived r)
    (sa : F.sa = .hashed) (m0 : 0 < M) (m1 : M ≤ card F.z.Salt) (m2 : M ≤ card F.z.D) (hE : Math.Steady E) (hw : wit.Valid)
    (hA : A.Meets (· matches .hash _) (Law.Plain (fun c => !(c matches .prove ..)) · 1) q d h)
    (hn : Law.Calls (· matches .prove ..) (A.tree ()).skel n) :
    let sim (p : Asker RG (Pt.Ans (S := F.S) (R := F.R) (X := F.X)) F.R.St Unit (Proof (F.opsAt μ)) Prop) :=
      (rom E Pt.law).Pr ((resalted (hashedTells (F.fakerAt μ) (F.tells _ (F.fakerAt μ))) r p).via wit.answer)
    let J : ℝ := 4 * F.R.more + 14
    let x := 2 * J * √(q * d * n / M); let e := J * (h * n / M + n ^ 2 / M) + 2 * n * (F.fakerAt μ).stuck
    |(rom E Pt.law).Pr ((A.shadow ()).via (proving wit (μ.prove (S := F.S) (F.opsAt μ)))) - sim (A.shadow ())| ≤
      √(4 * d + 1) * (√(sim (finder wit (Pt.salt · r) A) + e) + x) + x + e :=
  leanEndDerived F μ r G RG E wit A q d h n M ok ex gr fin co sa m0 m1 m2 hE hw
    (by convert hA using 4 <;> (rename_i c; cases c <;> rfl))
    (by convert hn using 2; rename_i c; cases c <;> rfl)
/-- On the cipher, the claim for an ending bounds the gap of the two games by the bound of CipherHides and the term of the chain. -/
theorem cipherSpelled (F : CipherTree) (ζ : Ending F.X) {C : F.X.Chain F.R} (K : Faker (wholeOps F.G F.z F.tree F.cap C F.sa F.co))
    (keep : Bool) (j μ : ℕ) crowd more (H : F.HidesAt ζ K keep j μ crowd more) (U : Type) [Fintype U] (E : Env G RG)
    (wit : Wits (S := F.S) F.R RG) (owner : F.R.St → U)
    (p : Asker RG (Two F.Ans F.MoreAns) F.R.St Unit (Proof (wholeOps F.G F.z F.tree F.cap C F.sa F.co)) Prop) (q d h n : ℕ)
    (hE : Math.Steady E) (hw : wit.Valid) (hp : Plays j q d h n p) :
    let p' := p.via F.split
    let wit' : Wits (S := F.S) F.R (Two RG F.MoreAns) := fun s => Core.left (wit s)
    |(F.world E).Pr ((do
        let κ ← sample (unif (U → F.z.Key))
        (if keep then Prod.fst <$> p'.serve remember [] else p').via (proving wit' fun x => ζ.rekeyed (κ (owner x.1)) x)).via F.route) -
      (F.world E).Pr ((((hashedTells K (.none K)).simulate True p').via wit'.answer).via F.route)| ≤
      F.boundAt K.stuck μ n (Core.work (j * q) d h) (crowd q d h n) + more (Core.work (j * q) d h) n :=
  H G U RG E wit owner p q d h n hE hw hp
/-- On the cipher the simulator makes at most 2 max(2, nb) k calls for a request that costs k hashes. -/
theorem routeSpelled (F : CipherTree) (C : F.X.Chain F.R) (K : Faker (wholeOps F.G F.z F.tree F.cap C F.sa F.co))
    (T : (wholeOps F.G F.z F.tree F.cap C F.sa F.co).Tells K) [∀ g, Nonempty (RG g)] (wit : Wits (S := F.S) F.R RG)
    (p : Asker RG (Two F.Ans F.MoreAns) F.R.St Unit _ α) (j q d h n k : ℕ) (hw : wit.Valid) (hp : Plays j q d h n p)
    (hk : ∀ x, Law.Calls Qrom.all (Ops.keep _ K x) k) :
    Counted Qrom.all (Sum.elim Sum.isRight Qrom.all) j q d (h + n * (2 * max 2 F.nb * k))
      (((T.simulate True (p.via F.split)).via (Wits.answer fun s => Core.left (wit s))).via F.route) :=
  (cipherLifts.1 F C K T G α RG wit p j q d h n k hw hp).2 hk
/-- The bounds with any salt, for each ending, on both chains. -/
theorem saltedSpelled : (∀ (F : Whole) (μ : Ending F.X), F.Fine → μ.Ok (S := F.S) F.R →
      let ε := fun stuck W n W' => salted (card F.Seed) (16 / card F.Seed ^ 2) F.classes F.co.load stuck W n (meet F.sa F.co n W')
      (∀ e, μ.QHides (S := F.S) (F.runFakerAt μ e) (.none _) true ε) ∧ μ.QHides (S := F.S) (F.fakerAt μ) (.none _) true
        fun stuck W n W' => ε stuck W n W' + chained (F.R.more + 3) (card F.z.D) W n) ∧
    (∀ (F : LeanForm) (μ : Ending F.X) (B : ℕ), F.Fine → μ.Ok (S := F.S) F.R → F.z.covers → 2 ^ card F.Head ≤ card F.Com →
      let ε := fun stuck W n W' => salted (2 ^ card F.Head) (F.spread B) (F.fibre B) F.co.load stuck W n (meet F.sa F.co n W')
      (∀ e, μ.QHides (S := F.S) (F.runFakerAt μ e) (F.tells _ _) true ε) ∧ μ.QHides (S := F.S) (F.fakerAt μ) (F.tells _ _) true
        fun stuck W n W' => ε stuck W n W' + chained (F.R.more + 3) (card F.z.D) W n) ∧
    ∀ (F : CipherTree) (ζ : Ending F.X) (j μ : ℕ), F.Fine → ζ.Ok (S := F.S) F.R → F.blocks < card F.Seed → F.co = .fresh → F.sent.isSome →
      let crowd (_ _ _ n : ℕ) : ℝ := n.choose (μ + 1) / card (F.A × F.B) ^ μ
      (∀ e, F.HidesAt ζ (F.runFakerAt ζ e) true j μ crowd fun _ _ => 0) ∧
        F.HidesAt ζ (F.fakerAt ζ) true j μ crowd (chained (F.R.more + 3) (card F.z.D)) :=
  ⟨wholeEndSalted, leanEndSalted, sentEndHides⟩
end Vrf.Vole.QHide
