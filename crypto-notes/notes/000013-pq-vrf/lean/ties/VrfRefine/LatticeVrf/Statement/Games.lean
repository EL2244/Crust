import VrfRefine.LatticeVrf.Statement.Calls
import Vrf.Lattice.Statement
/-! # The bounds of the design, in the games played with the code

At a table g of the hash, the code is a scheme whose results are those of the translated calls. Its value in a game on the random
oracle is the mean over g. Attackers are those of the model, with quantum queries to the hash. -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Rust lattice_vrf Vrf.Lattice Vrf.Core Classical Quantum MeasureTheory
open Common (Bytes Env sample unif Sends)

/-! ## Other code for a scheme -/
abbrev Answers : Bytes → Type := fun _ => cat1.Stream
structure Code (S : Scheme Bytes Answers) where
  keygen : Hashing cat1 (S.PK × S.SK)
  eval : S.PK → S.SK → S.In → Hashing cat1 (Option S.Out)
  prove : S.PK → S.SK → S.In → S.Aux → Hashing cat1 ((Option S.Proof × S.Leak) × S.SK)
  verify : S.PK → S.In → S.Proof → Hashing cat1 (Option S.Out)
abbrev Code.scheme {S} (C : Code S) := S.recode C.keygen C.eval C.prove C.verify
/-- The mean over a table of the random oracle. -/
def meanOf (f : Oracle → ℝ) : ℝ := ∫ g, f g ∂Measure.infinitePi fun _ => (unif cat1.Stream).toMeasure
section
variable {S : Scheme Bytes Answers} (C : Oracle → Code S) (U : S.Users)
/-! The games of Vrf.Core, with the code `C g` at the table g. -/
def wrong (T : S.Truth) (A : Unit → Hashing cat1 (List S.Claim)) := meanOf fun g => (C g).scheme.wrong (.fixed g) T A
def forks (A : Unit → Hashing cat1 (S.Claim × S.Proof)) := meanOf fun g => (C g).scheme.forks (.fixed g) A
def collides (A : Unit → Hashing cat1 (S.Claim × S.Claim)) := meanOf fun g => (C g).scheme.collides (.fixed g) A
def hits (T : S.PK → S.In → Set S.Out) (A : Unit → Hashing cat1 S.Claim) := meanOf fun g => (C g).scheme.hits (.fixed g) T A
def displays (w : List (S.PK × S.In × S.Out) → Prop) (A : Unit → Hashing cat1 (List S.Claim)) :=
  meanOf fun g => (C g).scheme.displays (.fixed g) w A
def steers {m N} (χ : PMF (Fin m → S.In)) (w : S.Fixed m N → (Fin m → Option S.Out) → Prop) (A : S.Owner m N) :=
  meanOf fun g => (C g).scheme.steers (.fixed g) χ w A
def gapAt (x : S.In) (a : S.Aux) := meanOf fun g => (C g).scheme.gapAt (.fixed g) x a
def chance {α : Type} (win : (g : Oracle) → ((C g).scheme.system U).Goal α) (A : (S.system U).Player α) :=
  meanOf fun g => ((C g).scheme.system U).chance (.fixed g) (win g) A
def gaps (due : (S.system U).Log → Fin U.n × S.In → Prop) :=
  chance (α := Fin U.n × S.In × S.Aux) C U fun g => Scheme.gaps (S := (C g).scheme) U due
def errs := chance (α := Fin U.n × S.In × S.Aux) C U fun g => Scheme.errs (S := (C g).scheme) U
def lies := chance (α := Fin U.n × S.In × S.Proof) C U fun g => Scheme.lies (S := (C g).scheme) U
def mauls := chance (α := Fin U.n × S.In × S.Proof) C U fun g => Scheme.mauls (S := (C g).scheme) U
def predicts (n : ℕ) := chance (α := List ((Fin U.n × S.In) × S.Out)) C U fun g => ((C g).scheme.system U).predicts n
def real (A : (S.system U).Player Prop) := meanOf fun g => ((C g).scheme.system U).real (.fixed g) A
def pseudorandom (μ : Fin U.n × S.In → PMF S.Out) (A : (S.system U).Tester) :=
  meanOf fun g => ((C g).scheme.system U).pseudorandom (.fixed g) μ A
/-- The games under any key have the values that they have for S on the random oracle, for each attacker, and so for the shadows of
quantum ones. -/
def SameVerdicts : Prop := let E := rom cat1
  (∀ T A, wrong C T A = S.wrong E T A) ∧ (∀ A, forks C A = S.forks E A) ∧ (∀ A, collides C A = S.collides E A) ∧
  (∀ T A, hits C T A = S.hits E T A) ∧ (∀ w A, displays C w A = S.displays E w A) ∧
  ∀ m N χ w (A : S.Owner m N), steers C χ w A = S.steers E χ w A
/-- So have the games with honest owners, for any crowd of them. -/
def SameOwners : Prop := let E := rom cat1
  (∀ x a, gapAt C x a = S.gapAt E x a) ∧ ∀ U : S.Users, let M := S.system U
    (∀ due A, gaps C U due A = M.chance E (Scheme.gaps U due) A) ∧ (∀ A, errs C U A = M.chance E (Scheme.errs U) A) ∧
    (∀ A, lies C U A = M.chance E (Scheme.lies U) A) ∧ (∀ A, mauls C U A = M.chance E (Scheme.mauls U) A) ∧
    (∀ A, real C U A = M.real E A) ∧ (∀ μ A, pseudorandom C U μ A = M.pseudorandom E μ A) ∧
    ∀ n A, predicts C U n A = M.chance E (M.predicts n) A
end

/-! ## The crate -/
/-- Words have 64 bits, so that every input of the model is a slice. -/
def Wide : Prop := Usize.max = 2 ^ 64 - 1
/-- The result of a call, and d if it panics, runs on, or cannot be made since a string is longer than memory. By Returns only the
last happens. -/
def result {α : Type} (r : Result α) (d : α) : α := if h : ∃ a, r = .ok a then h.choose else d
/-- The calls on the model's strings. -/
def onBytes {α : Type} (x : Bytes) (f : Slice U8 → Result α) : Result α := vec x >>= fun v => f v.deref
/-- k is what KeyGen derives from its seed. The games reach no other key (Reached), and the crate cannot hold one, so the model's code stands there. -/
def Made (g : Oracle) (k : SecretKey cat1) : Prop := Common.fixed g (expandSeed cat1 k.seed) = .pure k
/-- The crate at the table g. It gives the public key, outputs, proofs and verdicts, from the seed alone. Beside a proof the attacker
sees all that SPEC.md lets a prover show, and by corruption all that the seed determines, both as the model forms them. No claim says
that the code's timing shows no more. -/
def code (rule : Rule) (X : Ext) (D : Cache) (g : Oracle) : Code (scheme cat1 rule) where
  keygen := sample (unif Seed) >>= fun seed => (result (publicKey (arr _ seed)) [], ·) <$> expandSeed cat1 seed
  eval _ k x := if Made g k then pure (result (onBytes x.1 fun x => some <$> evaluates (arr _ k.seed) x) none) else some <$> evaluate cat1 k x
  prove _ k x rnd := (fun r => ((if Made g k then result (onBytes x.1 (proves (arr _ k.seed) · (arr _ rnd))) none else r.1, r.2), k)) <$>
    prove rule k x rnd
  verify pk x π := pure (result (onBytes pk fun pk => onBytes x.1 fun x => onBytes π (verifies pk x)) none)
/-- A claim on the family of verifiers that the crate gives. -/
def Judged (claim : (rule : Rule) → (Oracle → Code (scheme cat1 rule)) → Prop) : Prop := Wide → ∀ rule (X : Oracle → Ext) (D : Oracle → Cache),
  (∀ g, Computes (X g) g ∧ Cached (X g) (D g)) → claim rule fun g => code rule (X g) (D g) g
/-- A claim on the family of schemes that the crate gives, for a rule that its prover follows. -/
def Played (claim : (rule : Rule) → (Oracle → Code (scheme cat1 rule)) → Prop) : Prop := Wide → ∀ rule (X : Oracle → Ext) (D : Oracle → Cache),
  Precise cat1 rule → ProvesBy rule → (∀ g, Computes (X g) g ∧ Cached (X g) (D g)) → claim rule fun g => code rule (X g) (D g) g
/-- New keys are made from their seeds, and proving keeps them. -/
def Reached : Prop := ∀ rule X D g, (∀ k ∈ (Common.fixed g (code rule X D g).keygen).support, Made g k.2) ∧ (code rule X D g).scheme.Stateless
/-- Each call of `code` returns, if the strings offered as key and proof fit in memory. -/
def Returns : Prop := Wide → Always fun _ => ∀ (seed rnd : Seed) (x : Input), (∃ y, publicKey (arr _ seed) = .ok y) ∧
  (∃ y, (onBytes x.1 fun x => some <$> evaluates (arr _ seed) x) = .ok y) ∧ (∃ y, onBytes x.1 (proves (arr _ seed) · (arr _ rnd)) = .ok y) ∧
  ∀ pk π : Bytes, pk.length < 2 ^ 64 → π.length < 2 ^ 64 → ∃ y, (onBytes pk fun pk => onBytes x.1 fun x => onBytes π (verifies pk x)) = .ok y

/-- **The games have the model's values.** So the bounds below hold. Three parts of the theorems read no code, and stand as Vrf.Lattice
gives them: the independence of true outputs in Theorem 2, the rate of exact attempts in Theorem 3, and the lifts in Theorems 4 and 5. -/
def Carries : Prop := (Judged fun _ C => SameVerdicts C) ∧ Played fun _ C => SameOwners C
/-- **Theorem 1.** -/
def CodeUnique : Prop := Judged fun _ C => (∃ plain, AnyKey cat1 _ fun A q d h => ∀ l : ℕ, Short l A →
    wrong C ⟨trueOutput cat1, plain⟩ A ≤ work q d (h + 2 * l) / 2 ^ 128) ∧
  AnyKey cat1 _ fun A q d h => forks C A ≤ work q d (h + 4) / 2 ^ 128
/-- Uniqueness under honest keys, corrupted or not. -/
def CodeHonest : Prop := Played fun rule C => ∀ (U : (scheme cat1 rule).Users)
  (A : Attacker _ _ (Common.Two _ ((scheme cat1 rule).system U).Reply) _) (q d h N : ℕ), A.Caps Sum.isLeft 1 q d h →
    Sends Sum.isLeft A.shadow N → lies C U A.shadow ≤ work q d (h + U.n + 4096 * N + 2) / 2 ^ 128
/-- Under the public key of the seed, the code accepts the proof with another output than it evaluates. -/
def lied (X : Ext) (D : Cache) (c : Seed × Input × Bytes) : Prop :=
  let v := result (publicKey (arr _ c.1) >>= fun pk => onBytes pk fun pk => onBytes c.2.1.1 fun x => onBytes c.2.2 (verifies pk x)) none
  v ≠ none ∧ v ≠ result (onBytes c.2.1.1 fun x => some <$> evaluates (arr _ c.1) x) none
/-- The same, if the attacker chooses the seed. -/
def CodeAnySeed : Prop := Wide → ∀ (X : Oracle → Ext) (D : Oracle → Cache), (∀ g, Computes (X g) g ∧ Cached (X g) (D g)) →
  AnyKey cat1 (Seed × Input × Bytes) fun A q d h =>
    (meanOf fun g => (Env.fixed g).Pr (lied (X g) (D g) <$> A ())) ≤ work q d (h + 3) / 2 ^ 128
/-- **Theorem 2:** bias by choice of key and input, and on inputs that come after the keys. -/
def CodeUnbiased : Prop := Judged fun rule C => (AnyKey cat1 _ fun A q d h => ∀ (T : Bytes → Input → Set Output) (ε : ℝ),
  (∀ pk x, mass (unif Output) (T pk x) ≤ ε) → hits C T A ≤ work q d (h + 1) * ε) ∧
  ∀ (m : ℕ) (N : Type) (χ : PMF (Fin m → Input)) want (ε : ℝ) (A : Attacker Unit _ ((scheme cat1 rule).Fixes m N) (Fin m → Option Bytes))
    (q d h : ℕ), A.Caps Sum.isLeft 1 q d h → (∀ x, mass χ {y | ∃ i, y i = x} ≤ ε) →
    steers C χ want A.shadow - (scheme cat1 rule).allowed (rom cat1) χ want A.shadow (unif Output) ≤
      work q d (h + 2 * m) / 2 ^ 128 + √(work q d h * ε)
/-- **Theorem 3:** gaps at a fixed input, and at inputs chosen by an attacker who may ask for the seed. -/
def CodeComplete : Prop := Played fun rule C => (∀ x rnd, gapAt C x rnd ≤ 1 / 2 ^ 132) ∧ let U := (scheme cat1 rule).lasting 1 true
  ∀ (A : Attacker _ _ (Common.Two _ ((scheme cat1 rule).system U).Reply) _) (q d h N : ℕ), A.Caps Sum.isLeft 1 q d h →
    Sends Sum.isLeft A.shadow N → gaps C U (fun _ _ => True) A.shadow ≤ work q d (h + N + 1) / 2 ^ 132 ∧
      gaps C U (fun _ _ => True) A.shadow ≤ 2⁻¹ ^ (134.4 : ℝ) + work q d (h + N + 1) * 2⁻¹ ^ (132.4 : ℝ)
open Claims Claims.Step6 in
/-- **Theorems 4 and 5,** at both moduli of category 1: the distance to the ideal game, pseudorandomness and altered proofs. The
bounds keep the model's module-LWE advantages. The simulator and the reductions read no code, so their lifts (Still, Lifts and TestLifts)
stand as Vrf.Lattice.theorem4 and theorem5 give them. -/
def CodeSecret : Prop := Played fun rule C => ∀ v ∈ [(144, 11180, 99), (132, 10830, 90)],
  let S : Step6 := ⟨cat1, v.1, v.2.1⟩; let μ := fun _ => unif Output; let U := (scheme cat1 rule).lasting 1 false true; let M := user cat1 rule
  (Honest cat1 fun A q d h N => |real C U A.shadow - (rom cat1).Pr (((simulator cat1 rule).game μ).run A.shadow ())| ≤
    S.lattices A.shadow + rest 135 v.2.2 q d (h + 2 * N + 8) N) ∧
  (∀ (A : Attacker _ _ M.Tests Prop) (q d h N : ℕ), A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow N → N ≤ 2 ^ 64 →
    |pseudorandom C U μ A.shadow| ≤ S.lattices ((M.answers μ true).run A.shadow) +
      S.lattices ((M.answers μ false).run A.shadow) + 2 * rest 135 v.2.2 q d (h + 2 * N + 8) N) ∧
  Honest cat1 fun A q d h N => mauls C U A.shadow ≤
    work q d (h + 2 * N + 18) / 2 ^ 128 + S.lattices ((tester cat1).run A.shadow) + rest 135 v.2.2 q d (h + 2 * N + 18) N
open Claims Claims.Step6 in
/-- The same for n keys: sums of n bounds for one key. -/
def CodeMany : Prop := Played fun rule C => ∀ v ∈ [(144, 11180, 99), (132, 10830, 90)], ∀ n,
  let S : Step6 := ⟨cat1, v.1, v.2.1⟩; let μ := fun _ => unif Output; let U := crowd cat1 rule n; let M := user cat1 rule
  let all := (scheme cat1 rule).system U
  (Crowds (R := all.Tests) n fun A q d h N => |pseudorandom C U (fun _ => unif Output) A.shadow| ≤
    ∑ j, (let B := (single cat1 rule j).run A.shadow; S.lattices ((M.answers μ true).run B) + S.lattices ((M.answers μ false).run B)) +
      n * (2 * rest 135 v.2.2 q d (h + 2 * N + 8) N)) ∧
  Crowds (R := Common.Two _ all.Reply) n fun A q d h N => mauls C U A.shadow ≤
    ∑ j, S.lattices ((tester cat1).run ((forger cat1 rule j).run A.shadow)) +
      n * (work q d (h + 2 * N + 18) / 2 ^ 128 + rest 135 v.2.2 q d (h + 2 * N + 18) N)
end VrfRefine.LatticeVrf
