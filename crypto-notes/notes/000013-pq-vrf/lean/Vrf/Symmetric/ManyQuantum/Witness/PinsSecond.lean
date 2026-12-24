import Vrf.Symmetric.ManyQuantum.Witness.Figures
/-! # Pins: the classes, the reductions, and the claims read in full -/
noncomputable section
namespace Vrf.Symmetric.ManyQuantum.Witness
open Classical Vole Qrom AsconVrf AsconVrf.Many Quantum.Witness
open Vrf.Core hiding Played
open Common hiding right PK Block
open Nizk (rom)

/-- The claims are on all simulators that keep their counts, all numbers of owners and all attackers within the counts. -/
theorem classes : (∀ C : ∀ {G Z : Type} {RG : G → Type} {V : Z → Type} {D : Told RG V}, D.Mimic → ℕ → Env G RG → ((z : Z) →
    PMF (V z)) → Prop,
      Symmetric.Many.Each C ↔ EachTold fun D E ν => ∀ (X : D.Mimic) m, X.Ok → C X m E ν) ∧
    ∀ C, Many.EachCaller C ↔ ∀ (In : Type) [Fintype In] G c z r m
      (A : (named In G c z (.derived r)).Caller Cipher.Dg m fun _ : Bool × Block => Block) (q d h n : ℕ),
        A.Caps (Sum.elim Sum.isLeft all) 1 q d h →
      (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) → C In G c z r m A q d h n :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
section
variable {G Z : Type} {RG : G → Type} {V : Z → Type} {D : Told RG V} (X : D.Mimic) (m : ℕ)
/-- Each branch of the teller. A test goes to the owner of the statement's public key, and the player's answer is returned. -/
theorem teller : let up (c : G ⊕ Z) := left (R' := (D.F.keyed.testedAny m).Reply) (call c)
    let ask (c : (D.F.keyed.testedAny m).Ask) := right (R := Two RG V) (call c); let test := fun g => ask (.peek g); let T := X.teller m
    (∀ pk, T.first pk = left (Told.reads pk) >>= fun d => pure (pk, pk, d, X.start)) ∧ (∀ a s, T.last a s = pure a) ∧
    (∀ g s, T.host (.inl (.inl g)) s = (·, s) <$> up (.inl g)) ∧
    (∀ z s, T.host (.inl (.inr z)) s = (·, s) <$> (X.query s.2.2 z).via (Told.reply up test s.1)) ∧
    (∀ e s, T.host (.inr (.output e)) s = (·, s) <$> ask (.output e)) ∧
    (∀ i x s, T.host (.inr (.act (.prove i x ()))) s = ask (.output (i, x)) >>= fun y =>
      (left (D.F.claim (s.1 i) (s.2.1 i) x (y.getD D.y₀))).via up >>= fun t =>
        (fun r => ((r.1.map (y.getD D.y₀, ·), ()), s.1, s.2.1, r.2)) <$> (X.prove (D.st t) s.2.2).via (Told.reply up test s.1)) ∧
    (∀ pk g, Told.reply up test pk (.other g) = up (.inl g)) ∧ (∀ pk z, Told.reply up test pk (.hash z) = up (.inr z)) ∧
    (∀ pk s δ, Told.reply up test pk (.test s δ) =
      D.answer up (fun δ => (holder pk (D.back s).pk).elim (pure none) fun i => test (i, δ)) (.test s δ)) ∧
    ∀ (Y : Type) (μ : PMF Y) A, X.reduce m μ A = T.run ((Normal.toValues id Normal.named μ).run A) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => bind_congr fun _ => (_root_.map_bind ..).trans (bind_congr fun _ => Functor.map_map ..), fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
/-- Each branch of the predictor's inner host. A check goes to the owners, and an opening asks for the value. -/
theorem back [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (N : D.Named) (pk d l) :
    let up (c : G ⊕ Z) := left (R' := (D.F.keyed.probedAny m).Reply) (call c)
    let ask (c : (D.F.keyed.probedAny m).Ask) := right (R := Two RG V) (call c); let test := fun g => ask (.peek (.inl g))
    (∀ c, N.back pk X d (.inl c) l = (·, l) <$> (N.worldAny pk d c).via fun c => X.oracle up test pk c l) ∧
    (∀ e, N.back pk X d (.inr (.inl e)) l = ask (.output e) >>= fun y =>
      (fun r => ((y.getD D.y₀, r.1.1.map (N.rc ·.2)), r.2)) <$> X.proof up test pk d e (y.getD D.y₀) l) ∧
    (∀ g, N.back pk X d (.inr (.inr g)) l = (·, l) <$> ask (.peek (.inr g))) ∧
    D.users m = D.scheme.lasting m false true ∧ N.users m = N.scheme.lasting m false true :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
end
/-- The landing keeps the simulator still, and states the budget of the reduction and the first ideal bound. -/
theorem conjuncts {In Z Y : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {m} {μ : PMF Y} {S M law A B₀ B ε q d h u n}
    (l : Many.Lands (In := In) ν m μ (S := S) M law A B₀ B ε q d h u n) : M.Still law 3 ∧ BudgetAny (Many.ordered m B) q d h q d u n ∧
    (keyedOn (V := V) direct In (·.elim)).tellingAny m (idealWorld direct In (.random ν)) (unif _) (unif _) (Many.ordered m B) ≤
      min (Ideal.splitAny q d h n m loadAny 0)
        (Ideal.roundsAny q d h n m loadAny 0) + rareAny n m (work q d (u + m + 1 : ℕ)) + m / 2 ^ 234 :=
  ⟨l.1, l.2.2.2.1, l.2.2.2.2.1⟩
/-- For each error of hiding the claim holds with a key for the coins of each owner, with none, and with named hashes. -/
theorem reads (In G c z co) : (∀ sa C dg n₀ one ε, (AsconVrf.form In G c z co sa).QHides C dg n₀ one ε → ∀ m (Y : Type) (μ : PMF Y) q d h n,
      let D := withKey In G c z co sa C dg n₀; let D' := noKey In G c z co sa C dg n₀; let e := ε (leanFaker G z C dg n₀ sa co).stuck
      (∀ A : Calling (D.outputsAny m Y), Many.Meets A q d h n → Many.Lands Pt.law m μ (D.tells.simulator m Y (unif _) (unif _))
        (fun _ => μ) A.real
        (D.tells.reduce m μ A.real) (Many.passed m D.tells μ A) e q d h (h + 2 * n + m) n) ∧
      (co.Unkeyed → ∀ A : Calling (D'.outputsAny m Y), Many.Meets A q d h n →
        Many.Lands Pt.law m μ (D'.tells.simulator m Y (unif _) (unif _))
        (fun _ => μ) A.real (D'.tells.reduce m μ A.real) (Many.passed m D'.tells μ A) e q d h (h + 2 * n + m) n)) ∧
    (co.Unkeyed → let L := lean In G c z co 0
      ∀ one ε, L.QHides (digests (S := L.S) _ _) id rfl one ε → NamedHolds In G c z co (ε L.faker.stuck)) :=
  ⟨Main.reduction In G c z co, fun o => (Main.named In G c z co o).1⟩
/-- With derived coins at nine trees: the scheme, the still simulator, the predictor's counts and its chance at an ideal permutation. -/
theorem derivedReads (m) (A : (named Input trees 136 sizes (.derived ())).Caller Cipher.Dg m fun _ : Bool × Block => Block) (q d h n : ℕ)
    (a : A.Caps (Sum.elim Sum.isLeft all) 1 q d h) (b : ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) :
    let N := named Input trees 136 sizes (.derived ()); let S := probedOn Input (Hashes Input trees 136 sizes (.derived ()) .hashed) m
    let B := predictorOn A; let W := work q (max d (n + 2 : ℕ)) (h + n + m + 1 : ℕ)
    N.scheme.hashed Cipher.Dg = hashed Input trees 136 sizes (.derived ()) ∧ (N.honestly Cipher.Dg m).Still (fun _ => unif _) 3 ∧
    Played S.mark onP 1 (3 * q) (3 * d) (2 * h) B ∧
    (∀ pk, Counted S.mark onChecksAny 1 (3 * q) (3 * d) (2 * h + 2 * n + m) (B pk) ∧ Law.Calls requests (B pk) n) ∧
    (n + m < 2 ^ 64 → W ≤ 2 ^ 124 → S.chance (idealWorld direct Input (.random Pt.law)) (S.predicts (q + 1)) B ≤
      (√(99 * W / 2 ^ 128) + √((W / 2 ^ 134) ^ 4 + 1 / 2 ^ 61)) ^ 2 + m * Fintype.card Input / 2 ^ 320) :=
  have D := Main.derived Input trees 136 sizes () m A q d h n a b (2 ^ 256) Crt.exact_9_112 (meets.2.2.1 _)
    (by positivity) card_bits.ge card_bits.ge
  have L := Main.derivedLifts Input trees 136 sizes () m A q d h n a b
  ⟨D.1, D.2.1, L.1, L.2, fun x y => (Main.derivedIdeal Input trees 136 sizes () m A q d h n a b x y).1⟩
/-- A tester's advantage is at most δ at two players with its counts, for each form with keys for the coins and for named hashes. -/
theorem testers (In G c z co) (m) (Y : Type) (μ : PMF Y) (o : _ → Bool) (j q d h n) :
    (∀ sa C dg n₀, let S := (withKey In G c z co sa C dg n₀).outputsAny m Y
      ∀ (M : S.Sim) E (A : S.Tester) (o : _ → Bool), Sends Sum.isLeft A n → Played Sum.isLeft (Sum.elim o fun _ => false) j q d h A →
      let B (b : Bool) := (S.answers (fun _ => μ) b).run A
      |S.pseudorandom E (fun _ => μ) A| ≤ M.delta E (fun _ => μ) (B true) + M.delta E (fun _ => μ) (B false) ∧
        ∀ b, Sends Sum.isLeft (B b) n ∧ Played Sum.isLeft (Sum.elim o fun _ => false) j q d h (B b)) ∧
    (co.Unkeyed → let S := (named In G c z co).outputsAny m Y
      ∀ (M : S.Sim) E (A : S.Tester), Sends Sum.isLeft A n → Played Sum.isLeft (Sum.elim o fun _ => false) j q d h A →
      let B (b : Bool) := (S.answers (fun _ => μ) b).run A
      |S.pseudorandom E (fun _ => μ) A| ≤ M.delta E (fun _ => μ) (B true) + M.delta E (fun _ => μ) (B false) ∧
        ∀ b, Sends Sum.isLeft (B b) n ∧ Played Sum.isLeft (Sum.elim o fun _ => false) j q d h (B b)) :=
  ⟨fun sa C dg n₀ M E A o s u => have t := Main.tested _ _ _ _ _ _ Pt.law (forms In G c z co sa C dg n₀).1 tabled_law m Y μ M E A
      ⟨t.1, fun b => ⟨(t.2 b n s).1, (t.2 b n s).2 o j q d h u⟩⟩,
    fun k M E A s u =>
      have t := Main.namedTested _ _ _ _ (whole In G c z co) _ Pt.law ((forms ..).2.1 k) tabled_law (named In G c z co) m Y μ M E A
      ⟨t.1, fun b => ⟨(t.2 b n s).1, (t.2 b n s).2 o j q d h u⟩⟩⟩
/-- The same with derived coins, for a tester that calls the permutation. -/
theorem derivedTester (In : Type) (G c z r m) : let N := named In G c z (.derived r); let S := N.outputsAny m Cipher.Dg
    ∀ (M : S.Sim) E μ (A : Quantum.Attacker S.Pub (_ ⊕ Bool × Block) (Two S.Tests fun _ => Block) Prop) (q d h n : ℕ),
    A.Caps (Sum.elim Sum.isLeft all) 1 q d h → (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) →
    let B (b : Bool) : N.Caller Cipher.Dg m fun _ : Bool × Block => Block := let C := S.answers μ b
      A.inside ⟨C.σ, fun k => left (C.first k), onward C.host, fun a s => left (C.last a s)⟩
    (∀ b, (B b).Caps (Sum.elim Sum.isLeft all) 1 q d h ∧ ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) ((B b).tree k).skel n) ∧
    |S.pseudorandom E μ fun k => (solve (both Ascon.P) (A.tree k)).shadow A.start| ≤
      M.delta E μ (computing (B true)) + M.delta E μ (computing (B false)) := Main.derivedTested In G c z r m
/-- With keys for the coins the teller and the holder of H′ keep the counts. So does the renamer, and names leave δ as it is. -/
theorem lifts (In G c z co) (m j q d h n) : (∀ sa C dg n₀, let D := withKey In G c z co sa C dg n₀
      (∀ A : (D.crowd m).Player Prop, Sends Sum.isLeft A n → let B := (D.tells.teller m).run A; let a := (D.F.keyed.testedAny m).mark
        (∀ pk, Law.Calls asks (B pk) n) ∧ (Played Sum.isLeft onZ j q d h A → Played a tests j q d h B) ∧
        ∀ o r w, Played Sum.isLeft (onG o) j q d h A → (∀ pk, Law.Calls (Sum.elim o fun _ => false) (D.F.read pk) r) →
          (∀ pk c x y, Law.Calls o (D.F.claim pk c x y) w) → (∀ s k, Law.Calls o (D.F.witness s k) 0) →
          Played a (hashes o) j q d (m * r + (1 + w) * n + h) B) ∧
      ∀ (Y : Type) (μ : PMF Y) (A : (D.outputsAny m Y).Player Prop), Sends Sum.isLeft A n →
        let B : (D.crowd m).Player Prop := (Normal.toValues id Normal.named μ).run A
        Sends Sum.isLeft B n ∧ (Played Sum.isLeft (belowOuter onZ) j q d h A → Played Sum.isLeft onZ j q d h B)) ∧
    (co.Unkeyed → let D := whole In G c z co; let N := named In G c z co; let E := hashWorld In G c z
      ∀ ω η (A : (N.crowd m).Player Prop), Sends Sum.isLeft A n → let B := (N.renamerAny m).run A
        (N.simAny D.tells m ω).delta E (fun _ => η) A = (D.tells.sim m ω).delta E (fun _ => η) B ∧ Sends Sum.isLeft B n ∧
        (Played Sum.isLeft onZ j q d h A → Played Sum.isLeft onZ j q d h B)) :=
  ⟨fun sa C dg n₀ => have k := (forms In G c z co sa C dg n₀).1
      ⟨fun A => Main.tellerLifts _ _ _ _ _ _ Pt.law k tabled_law _ m (Told.tells_ok _) A j q d h n,
        fun Y μ A s => have t := Main.holderLifts _ _ _ _ _ _ Pt.law k tabled_law m Y μ A n s; ⟨t.1, t.2 onZ j q d h fun _ => rfl⟩⟩,
    fun o ω η A s =>
      have t := (Main.namedValues _ _ _ _ (whole In G c z co) _ Pt.law ((forms ..).2.1 o) tabled_law _ m (Told.tells_ok _) _ 2 ω η
        (named_ok ..)).2 A
      ⟨t.1, (t.2 n s).1, ((t.2 n s).2 j q d h).1⟩⟩
end Vrf.Symmetric.ManyQuantum.Witness
