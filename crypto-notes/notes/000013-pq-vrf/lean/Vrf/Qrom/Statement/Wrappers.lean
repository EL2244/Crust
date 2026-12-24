import Vrf.Qrom.Statement.Relays
import Vrf.Qrom.Statement.Digest
import Vrf.Qrom.Statement.Costs
/-! # Pins of the wrappers of the normal form, and counts for its smaller reductions -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right

/-! ## Pins -/
/-- The inner hash reads key and input in all three programs, pools keep the verifier, and the wide scheme of OneShot is as
correct as the old one. -/
def Verifies : Prop := ∀ (Q : Type) (R : Q → Type) (S : Scheme Q R),
  (∀ (X : Type) pk (x : X), let H : Prog _ (Hash R (S.PK × X) S.In) S.In := call (Sum.inr (pk, x))
    (∀ p, (inner S X).verify pk x p = H >>= fun u => left (S.verify pk u p)) ∧ ∀ k,
      (inner S X).eval pk k x = (H >>= fun u => left (S.eval pk k u)) ∧
      ∀ a, (inner S X).prove pk k x a = H >>= fun u => left (S.prove pk k u a)) ∧
  (∀ [Fintype S.In] [Nonempty S.In] r pk, (pooled S r).verify pk = S.verify pk.1) ∧
  ∀ Γ E x a, (OneShot.wide S Γ).gapAt E x a = S.gapAt E x a
/-- The claims on each system or scheme leave none out. Random oracles and the ideal cipher are tables, and values that call an
oracle meet the premise on short values at their count. -/
def Classes : Prop :=
  (∀ P, Each P → ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) W (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y) E,
    Tabled E all → P W cell name μ E) ∧
  (∀ P, OneShot.Each P → ∀ (Q Y : Type) (R : Q → Type) (S : Scheme Q R) Γ (μ : PMF Y) E, P S Γ Y μ E) ∧
  (∀ (Q P Y : Type) (R : Q → Type) (E : Env Q R) (μ : PMF Y), Tabled E all → Tabled (world E P μ) all) ∧
  (∀ (K X : Type) [Fintype K] [Fintype X], Tabled (idealCipher K X) all) ∧
  ∀ (Q X : Type) (R : Q → Type) (S : Scheme Q R) n plain corrupt asked m, let W := hashedValues S X n plain corrupt asked
    ((∀ pk k u, Law.Plain all (S.eval pk k u) m) → W.Short (m + 1)) ∧ ∀ (_ : W.Short 0) (_ : Fin n → S.PK × S.SK), IsEmpty (Fin n × X)
/-- The terms for equal names are 0 if names differ, also beside oracles, and tests that never say yes have Adv_weak 0. With the pair of
key and input as the name, the reduction of (f) with names is that of (f). -/
def Terms : Prop := ∀ (Q J Y : Type) (R : Q → Type) (E : Env Q R),
  (∀ (En : Type) (S : System Q R) (name : S.Pub → En → J), (∀ k, Injective (name k)) →
    clashes name E = 0 ∧ ∀ (M : S.Sim) η, clash name M E η = 0) ∧
  (∀ (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] [Fintype S.Out] [Nonempty S.Out] n r fake,
      weak S n r E fake (fun _ => pure False) = 0) ∧
  ∀ (N : Type) (S : Verifier Q R) (μ : PMF Y) m (χ : PMF (Fin m → S.In)), let code (k : S.PK) (x : S.In) : Prog Q R _ := pure (k, x)
    (∀ A : (S.hashed Y).Owner m N, sameName code μ χ E A = 0) ∧ toClaimsBy (N := N) code μ χ = toClaims μ χ
/-- A call of H′ under the name of an entry is the guess at that entry, and no other call is a guess. -/
def Guessed : Prop := ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) (cell : En → S.Entry) (name : S.Pub → En → J) k,
  (∀ e v, Injective (name k) → guess (Y := Y) cell name k (.inl (.inr (name k e, v))) = some (cell e, v)) ∧
  (∀ j v, j ∉ Set.range (name k) → guess (Y := Y) cell name k (.inl (.inr (j, v))) = none) ∧
  (∀ x, guess (Y := Y) cell name k (.inl (.inl x)) = none) ∧ ∀ c, guess (Y := Y) cell name k (.inr c) = none
/-- Checks log whether an act was carried out and pass peeks on. The systems of (e) and of the drawn target obey both flags. -/
def Logs : Prop := ∀ (Q : Type) (R : Q → Type),
  (∀ (S : System Q R) (W : Valued S) any k s l, (∀ a, (probed W any).act k a (s, l) =
    (fun r => (r.1, r.2, (a, S.done a r.1) :: l)) <$> S.act k a s) ∧ ∀ p, (probed W any).peek k (.inl (.inl p)) (s, l) = S.peek k p s) ∧
  ∀ (X : Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] n r plain (corrupt asked : Bool) i z,
    let H := probed (hashedValues S X n plain corrupt asked) true; let P := probed (poolValues S n r plain corrupt asked) true
    let T := probed (ownValues S n plain corrupt asked) true; let y (s : Fin n → S.SK × S.SK) := if corrupt then some (s i).2 else none
    (∀ k s, Prod.fst <$> H.act k (.corrupt i) s = pure (y s.1)) ∧ (∀ k s, Prod.fst <$> P.act k (.corrupt i) s = pure (y s.1)) ∧
    (∀ k s, Prod.fst <$> T.act k (.corrupt i) s = pure (y s.1)) ∧ (∀ x a, H.done (.prove i x a) (none, z) = asked) ∧
    ∀ u a, P.done (.prove i u a) (none, some z) = asked ∧ T.done (.prove i u a) (none, z) = asked
/-- Values inside and outside B are the outputs of the system. In the instance both are E_a(k) + k for a = H(pk, x), under the key k that
the public key binds. -/
def Shows : Prop := (∀ (Q : Type) (R : Q → Type) (S : System Q R) (B : Set S.Entry) k s, (within S B).start = S.start ∧
    (∀ e, (within S B).output k e s = S.output k e s) ∧ ∀ e, (within S B).peek k e s = S.output k e s) ∧
  ∀ (K X Seed In : Type) [Fintype K] [Fintype X] [AddCommGroup X] [Fintype Seed] [Nonempty K] [Nonempty Seed] (key : Seed → Bool → K)
    (b : K → X) (B : Finset In) (g : ∀ c, Calls K X Seed In c), let E (a : K) (x : X) : X := g (.inl (a, true, x))
    let S := cipher key b B; let v pk (x : In) k := E (g (.inr (pk, x))) k + k; let mask s c k := E (key s c) (k + b (key s c)) + k
    (∀ pk x k, fixed g (S.output pk x k) = .pure (some (v pk x k))) ∧ (∀ pk x k, fixed g (S.peek pk x k) = .pure (v pk x k)) ∧
    fixed g S.start = (unif Seed).bind fun s => (unif X).map fun k => ((s, mask s false k, mask s true k), k)

/-- The reductions search nothing at either end: they hand on the public data, and return the attacker's last word, or its guess at the
input in the row. A hash under a name or key of no user goes to the private oracle. -/
def Passes : Prop := ∀ (Q J Y En : Type) (R : Q → Type),
  (∀ (S : System Q R) (W : Valued S) (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y) any wide k a,
    let V := toValues cell name μ; let C := toChecks W cell name μ any wide; let T := toRandom cell name μ
    (V.first k = pure (k, k) ∧ C.first k = pure (k, k) ∧ T.first k = pure (k, k)) ∧
    (V.last a k = pure a ∧ C.last a k = pure a ∧ T.last a k = pure a) ∧
    (∀ z, V.host (.inl (.inr z)) k = .ask (.inr z) (fun y => .ret (y, k)) ∧
      T.host (.inl (.inr z)) k = .ask (.inr (.inl z)) (fun y => .ret (y, k)) ∧
      (z.1 ∉ Set.range (name k) → C.host (.inl (.inr z)) k = .ask (.inr (.inl z)) fun y => .ret (y, k))) ∧
    ∀ (P : Prover S) s, P.layer.last a s = pure a) ∧
  ∀ (X : Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] [Fintype X] [Fintype S.Out] [Nonempty S.Out] n r plain corrupt asked b k,
    let D := fromRows S X n; let I := fromInputs S X n r plain corrupt asked b
    D.first k = pure (k, k) ∧ (∀ a, D.last a k = pure a) ∧
    (∀ e, D.host (.inr (.output e)) k = .ask (.inr e.2) fun y : Row S n => .ret ((y e.1).2, k)) ∧
    I.first k = pure (k, k, []) ∧ (∀ s, I.last none s = pure none) ∧
    (∀ e v s, I.last (some (e, v)) s = .ask (.inr e.2) fun y : Fin n → S.In => .ret (some ((e.1, y e.1), v))) ∧
    ∀ Γ (μ : PMF Y) U a, (OneShot.narrow S Γ Y μ U).last a () = pure a ∧
      ∀ c pk x p p', OneShot.first S Γ c ((.inl pk, x, .inl p), .inl p') = ((pk, x, p), p') ∧
      OneShot.second S Γ ((.inl pk, x, .inl p), .inl p') = none

/-! ## Counts -/
/-- The reductions of (f) list at most one claim for each key, and the one for wrong outputs keeps the length of the list. -/
def Lists : Prop := ∀ (Q J Y N : Type) (R : Q → Type) (S : Verifier Q R) (μ : PMF Y) (m : ℕ) (χ : PMF (Fin m → S.In)),
  (∀ A, Short m ((toClaims (N := N) μ χ).run A)) ∧
  (∀ (code : S.PK → S.In → Prog Q R J) A, Short m ((toClaimsBy (N := N) code μ χ).run A)) ∧
  ∀ A : Unit → Prog _ _ (List S.Claim), Short (α := S.Claim) m A → Short m ((holding (S := S) μ id).run A)
/-- The guesser of the classical case adds no call of the oracles below and no act, and makes one test for a hash, output or peek. -/
def GuesserCalls : Prop := Each fun W cell name μ _ => ∀ A N k, let B := (guesser W cell name μ).run A k
  (Law.Calls (· matches .inl (.inl _)) (A k) N → Law.Calls Sum.isLeft B N) ∧
  (Law.Calls (· matches .inr (.act _)) (A k) N → Law.Calls (· matches .inr (.act (.inl _))) B N) ∧
  (Law.Calls (fun c => !c matches .inl (.inl _) | .inr (.act _)) (A k) N → Law.Calls (· matches .inr (.peek _)) B N)
/-- The code that removes tests keeps acts and guesses, and runs `defined` once for a gap
test. Stored values cost one request for an act. -/
def TestCalls : Prop := ∀ (Q : Type) (R : Q → Type),
  (∀ (S : System Q R) (W : Valued S) defined B N, let B' := (untested W defined).run B
    ((∀ k, Law.Calls (· matches .inr (.act _)) (B k) N) → ∀ k, Law.Calls (· matches .inr (.act _)) (B' k) N) ∧
    ∀ m, (∀ k c, Law.Calls all (defined k c) m) → (∀ k, Law.Calls (· matches .inl _ | .inr (.peek (.inl (.inr _)))) (B k) N) →
      ∀ k, Law.Calls Sum.isLeft (B' k) (max m 1 * N)) ∧
  ∀ (S : Scheme Q R) n asked h defined B N, Sends (probed (scheme.valued S (S.lasting n false asked) h) false).mark B N →
    Sends Sum.isLeft ((stored S n asked h defined).run B) (2 * N)
/-- A tester played as a player keeps its calls of H′, and the reduction for honest keys beside one-shot keys sends no more requests. -/
def TesterCalls : Prop := (∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) (cell : En → S.Entry) (name : S.Pub → En → J)
    (A : (hashed S Y cell name).Tester) k h, Law.Calls onHash (A k) h → Law.Calls onHash (asked A k) h) ∧
  OneShot.Each fun S Γ Y μ _ => ∀ U A N, Sends Sum.isLeft A N → Sends Sum.isLeft ((OneShot.narrow S Γ Y μ U).run A) N
/-- The reduction from Adv_sup to Adv_prf as code. -/
def outputting {Q : Type} {R : Q → Type} (S : System Q R) (B : Set S.Entry) (α : Type) :
    Code S.Pub (Two R (within S B).Reply) α S.Pub (Two R (silent S).Reply) α :=
  ⟨Unit, fun i => pure (i, ()), fun c s => (·, s) <$> match c with
    | .inl x => left (call x)
    | .inr (.output e) => right (call (R := (silent S).Reply) (.output e))
    | .inr (.peek e) => right (call (R := (silent S).Reply) (.output e)), fun a _ => pure a⟩
/-- It keeps a quantum attacker's slots, layers and calls, and the number of requests. -/
def OutsideLifts : Prop := ∀ (Q α : Type) (R : Q → Type) (S : System Q R) (B : Set S.Entry), let c := outputting S B α
  (∀ A k, c.run A k = outputs S B A k) ∧ (∀ A, Lifted c all all 0 A) ∧
  ∀ A N, Sends Sum.isLeft A N → Sends Sum.isLeft (c.run A) N
/-- At n = 2^128 classical hashes the last terms of (d) and (e) fall below 1 between |U| = 2^385 and 2^386, and between 2^388 and 2^389. -/
def Cubic : Prop := let n : ℝ := 2 ^ 128; let d (U : ℝ) := Real.pi ^ 2 * (2 * 0 + n) ^ 3 / (3 * U)
  let e (U : ℝ) := collisionBound (0 + n) (0 + n) (n + 1) (1 / U)
  1 < d (2 ^ 385) ∧ d (2 ^ 386) < 1 ∧ 1 < e (2 ^ 388) ∧ e (2 ^ 389) < 1
end Vrf.Qrom.Normal
