import Vrf.Qrom.Statement.Checked
/-! # Names that hold a digest of the key (the normal form, with H′(H(pk), x, v) as the output)

For honest keys, a system whose names read a digest is as good as the system that publishes the digest, so parts (a), (b), (c) and the
classical case apply to that system. Their reductions compute the digest first, and the chance that two names are equal now
includes a collision of digests. Under any key, parts (f) and (g) are stated for names that an oracle computes. -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
variable {Q J D En Y α : Type} {R : Q → Type}

/-! ## Honest keys -/
section Honest
/-- The system that publishes a digest of its public data. -/
@[reducible] def published (S : System Q R) (digest : S.Pub → Prog Q R D) : System Q R := { S with
  Pub := S.Pub × D, start := do let y ← S.start; (fun d => ((y.1, d), y.2)) <$> digest y.1,
  output := fun k => S.output k.1, act := fun k => S.act k.1, peek := fun k => S.peek k.1 }
variable {S : System Q R} (digest : S.Pub → Prog Q R D)
def Valued.published (W : Valued S) : Valued (published S digest) :=
  ⟨fun k => W.val k.1, fun k => W.plain k.1, fun k => W.keeps k.1, fun k => W.shows k.1⟩
/-- A player that computes the digest itself. -/
def digesting (B : (published S digest).Player α) : S.Player α := fun k => do B (k, ← left (digest k))
/-- A simulator that computes the digest on its own oracles. -/
def publishing (M : S.Sim) : (published S digest).Sim :=
  { M with start := do let y ← M.start; (fun r => ((y.1, r.1), r.2)) <$> (digest y.1).serve M.oracle y.2 }
variable (cell : En → S.Entry) (name : S.Pub × D → En → J) (code : S.Pub → En → Prog Q R J)
/-- A simulator that keeps the digest to itself. -/
def keeping (M : (hashed (published S digest) Y cell name).Sim) : (S.hashed Y cell code).Sim :=
  { M with start := (fun y => (y.1.1, y.2)) <$> M.start }
/-- On each table, `code` computes the name from the digest. -/
def Names : Prop := (∀ k, NoDraw (digest k)) ∧ ∀ g k e, fixed g (code k e) = fixed g ((fun d => name (k, d) e) <$> digest k)
end Honest
/-- Games on outputs are those of the system that publishes the digest. -/
def Publishes : Prop := ∀ (Q J D Y En : Type) (R : Q → Type) (S : System Q R) (digest : S.Pub → Prog Q R D) (cell : En → S.Entry)
  (name : S.Pub × D → En → J) code (μ : PMF Y) (E : Env Q R) ν, Names digest name code → Tabled E all →
  (∀ M A, (keeping digest cell name code M).delta (world E _ μ) ν A = M.delta (world E _ μ) ν fun k => A k.1) ∧
  (∀ A, (S.hashed Y cell code).pseudorandom (world E _ μ) ν A =
    (hashed (published S digest) Y cell name).pseudorandom (world E _ μ) ν fun k => A k.1) ∧
  ∀ M k, M.Still ν k → (keeping digest cell name code M).Still ν k
/-- Games on the values of that system are games on the values of S, at a player that adds the n calls of the digest. -/
def Digests : Prop := ∀ (Q D : Type) (R : Q → Type) (S : System Q R) (digest : S.Pub → Prog Q R D) (E : Env Q R),
  (∀ (M : S.Sim) η, (∀ B, (publishing digest M).delta E η B = M.delta E η (digesting digest B)) ∧
    ∀ k, M.Still η k → (publishing digest M).Still η k) ∧
  (∀ (W : Valued S), (∀ any B, (probed (W.published digest) any).chance E (guesses _ any) B =
      (probed W any).chance E (guesses W any) (digesting (S := probed W any) digest B)) ∧
    (∀ B, (probed (W.published digest) false).guessing.chance E (foretold _) B =
      (probed W false).guessing.chance E (foretold W) (digesting (S := (probed W false).guessing) digest B)) ∧
    ∀ m, W.Short m → (W.published digest).Short m) ∧
  ∀ (α : Type) (A : Attacker (S.Pub × D) _ (Two R S.Reply) α) o ok q d h n, A.Meets o ok q d h →
    (∀ k, Law.Calls (o ∘ .inl) (digest k) n) → let B := A.around (fun k => (fun d => ((k, d), ())) <$> left (digest k)) fun a _ => pure a
    B.Meets o ok q d (n + h) ∧ ∀ k, Same (digesting digest A.shadow k) (B.shadow k)
/-- **Part (a) with a digest.** The last term is the chance that two names are equal in the ideal game of M. -/
def DigestPseudorandom : Prop := ∀ (Q J D Y En : Type) (R : Q → Type) (S : System Q R) (digest : S.Pub → Prog Q R D) (cell : En → S.Entry)
  (name : S.Pub × D → En → J) code (μ : PMF Y) (M : S.Sim) η k (E : Env Q R) (ε : ℝ) (A : (S.hashed Y cell code).Player Prop) j q d h,
  Names digest name code → M.Still η k → Tabled E all → 0 ≤ ε → (∀ c, Spread (η c) ε) →
  (∀ i, Counted (S.hashed Y cell code).mark onHash j q d h (A i)) →
  let N := keeping digest cell name code (simulator (S := published S digest) cell name (publishing digest M) η)
  N.Still (fun _ => μ) (max k 3) ∧ N.delta (world E _ μ) (fun _ => μ) A ≤
    M.delta E η (digesting digest ((toValues (S := published S digest) cell name μ).run fun k => A k.1)) + √(work (j * q) d h * ε) +
    E.Pr ((M.game η).run (fun k => (fun d => ¬ Injective (name (k, d))) <$> left (digest k)) ())
/-- For a scheme with the name (H(pk), x) the digest lists the hashes of the keys, and names differ if these do (Cases). -/
def DigestCases : Prop := ∀ (Q D : Type) (R : Q → Type) (S : Scheme Q R) (U : S.Users) (H : S.PK → Prog Q R D), (∀ pk, NoDraw (H pk)) →
  Names (S := S.system U) (fun k => each U.n fun i => H (k i)) (fun k => named (X := S.In) k.2) (fun k e => (·, e.2) <$> H (k e.1)) ∧
  ∀ Y, (S.hashedBy Y fun pk x => (·, x) <$> H pk).system U = (S.system U).hashed Y id fun k e => (·, e.2) <$> H (k e.1)

/-! ## Any key -/
section Bias
variable {S : Verifier Q R} {N : Type} {m : ℕ} (code : S.PK → S.In → Prog Q R J) (μ : PMF Y) (χ : PMF (Fin m → S.In))
/-- The reduction of (f), as toClaims. -/
def toClaimsBy : Layer Unit ((S.hashedBy Y code).Fixes m N) (Fin m → Option S.Proof) Unit R (List S.Claim) :=
  let c := (S.hashedBy Y code).late (N := N) χ fun _ _ => pure False
  ⟨c.σ, J × S.Out, fun _ => Y, fun _ => μ, c.first, c.host, fun p s =>
    pure (Option.elim s [] fun f => (List.finRange m).filterMap fun i => (p i).map (f.1.1 i, f.2 i, ·))⟩
/-- The chance that the owner's pairs of key and input differ and two of them have one name. -/
def sameName (E : Env Q R) (A : (S.hashedBy Y code).Owner m N) : ℝ := (world E _ μ).Pr
  (((S.hashedBy Y code).late χ fun f _ => (¬ Injective ·) <$> left (each m fun i => code (f.1.1 i) (f.2 i))).run A ())
end Bias
/-- **Part (f) with names from an oracle,** each of which shows its input. -/
def LateBy : Prop := ∀ (Q J Y N : Type) (R : Q → Type) (S : Verifier Q R) (code : S.PK → S.In → Prog Q R J) (input : J → S.In) (E : Env Q R)
  (μ : PMF Y) (T : S.Truth) (m : ℕ) (χ : PMF (Fin m → S.In)) want (A : (S.hashedBy Y code).Owner m N) (ε : ℝ) j q d h,
  (∀ k x, NoDraw (code k x) ∧ Leaves (input · = x) (code k x)) → Tabled E all → 0 ≤ ε →
  (∀ x, Core.mass χ {xs | ∃ i, xs i = x} ≤ ε) → Counted Sum.isLeft onHash j q d h (A ()) →
  (S.hashedBy Y code).steers (world E _ μ) χ want A ≤ (S.hashedBy Y code).allowed (world E _ μ) χ want A μ +
    S.wrong E T ((toClaimsBy code μ χ).run A) + sameName code μ χ E A + √(work (j * q) d h * ε)
/-- The reduction keeps a quantum owner's slots and layers, and adds no call. -/
def LateByLifts : Prop := ∀ (Q J Y N : Type) (R : Q → Type) (S : Verifier Q R) (code : S.PK → S.In → Prog Q R J) (μ : PMF Y) (m : ℕ) χ q d h
  (A : Attacker Unit _ ((S.hashedBy Y code).Fixes m N) (Fin m → Option S.Proof)), A.Caps Sum.isLeft 1 q d h →
  let L := toClaimsBy code μ χ; let mark : Q ⊕ J × S.Out → Bool := Sum.elim all fun _ => true
  Counted Sum.isLeft onHash 1 q d h (A.shadow ()) ∧ (A.through L).Within mark (Law.Plain mark · 1) q d h ∧
    Same (L.run A.shadow ()) (aside L.ν ((A.through L).shadow ()))
/-- **Part (g) with names from an oracle,** where the name fixes a set that holds the target. -/
def ChosenBy : Prop := ∀ (Q J Y : Type) (R : Q → Type) (S : Verifier Q R) (code : S.PK → S.In → Prog Q R J) (E : Env Q R) (μ : PMF Y)
  (target : S.PK → S.In → Set Y) (G : J → Set Y) (A : Unit → Prog _ (Hash R (J × S.Out) Y) S.Claim) (p : ℝ) j q d h,
  (∀ k x, NoDraw (code k x) ∧ Leaves (target k x ⊆ G ·) (code k x)) → Tabled E all → 0 ≤ p → (∀ u, Core.mass μ (G u) ≤ p) →
  Counted all Sum.isRight j q d h (A ()) → (S.hashedBy Y code).hits (world E _ μ) target A ≤ work (j * q) d (h + 1) * p
end Vrf.Qrom.Normal
