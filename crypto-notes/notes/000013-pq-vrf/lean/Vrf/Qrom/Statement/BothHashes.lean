import Vrf.Qrom.Statement.Wrappers
/-! # Both hashes at once (part (a) of the normal form with (d), and (d) for Adv_sup)

The reduction of (a) holds H′ as a private oracle. To enter (d) that oracle moves below the inner hash H. -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
variable {Q Z : Type} {R : Q → Type}

/-- The scheme beside further oracles, which it does not read. -/
abbrev below (S : Scheme Q R) (V : Z → Type) : Scheme (Q ⊕ Z) (Two R V) := S.via fun x => call (R := Two R V) (.inl x)
/-- Private oracles move below H. -/
def sinking {P M : Type} (R : Q → Type) (V : Z → Type) (U : Type) (RM : M → Type) (I α : Type) :
    Code I (Two (Two (Hash R P U) RM) V) α I (Two (Hash (Two R V) P U) RM) α :=
  ⟨Unit, fun i => pure (i, ()), fun c s => (·, s) <$> match c with
    | .inl (.inl (.inl x)) => left (left (left (call x))) | .inl (.inl (.inr p)) => left (right (call (R := fun _ => U) p))
    | .inl (.inr m) => right (call m) | .inr z => left (left (right (call z))), fun a _ => pure a⟩
/-- Adv_prf on hashed inputs and Adv_weak stay. -/
def Sinks : Prop := ∀ (Q Z X : Type) (R : Q → Type) (V : Z → Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] (n : ℕ) (E : Env Q R)
  (ν : (z : Z) → PMF (V z)) (fake : Prog Q R (Fin n → S.PK)), Tabled E all → let E' := beside E (.random ν); let S' := below S V
  (∀ η p, (faked ((inner S X).system ((inner S X).lasting n)) (left fake)).delta (world E _ (unif S.In)) η (fun k => aside ν (p k)) =
    (faked ((inner S' X).system ((inner S' X).lasting n)) (left (left fake))).delta (world E' _ (unif S.In)) η
        ((sinking R V _ _ _ _).run p)) ∧
  ∀ [Fintype S.Out] [Nonempty S.Out] r D, weak S' n r E' (left fake) D = weak S n r E fake fun i => aside ν (D i)
/-- So do Adv_chk and Adv_unp on hashed inputs and in pools. -/
def SinksChecks : Prop := ∀ (Q Z X : Type) (R : Q → Type) (V : Z → Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] (n r : ℕ)
  (E : Env Q R) (ν : (z : Z) → PMF (V z)) plain plain' corrupt asked any, Tabled E all → let E' := beside E (.random ν); let S' := below S V
  let W := hashedValues S X n plain corrupt asked; let W' := hashedValues S' X n plain' corrupt asked
  let P := poolValues S n r plain corrupt asked; let P' := poolValues S' n r plain' corrupt asked
  (∀ p, (probed W any).chance (world E _ (unif S.In)) (guesses W any) (fun k => aside ν (p k)) =
    (probed W' any).chance (world E' _ (unif S.In)) (guesses W' any) ((sinking R V _ _ _ _).run p)) ∧
  ∀ p : _ → _, (probed P any).chance E (guesses P any) (fun k => aside ν (p k)) =
    (probed P' any).chance E' (guesses P' any) fun k => lowered (p k)
/-- **The normal form from weak pseudorandomness,** for outputs H′(pk, x, f(k, H(pk, x))) with no proofs. The attacker makes h classical
calls and requests in all. The test D runs it once, under the reductions of (a) and (d), with the attacker's slots and layers. -/
def BothHashes : Prop := ∀ (Q X Y : Type) (R : Q → Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] [Fintype X] [Fintype S.Out]
  [Nonempty S.Out] (n r : ℕ) (E : Env Q R) (μ : PMF Y) (fake : Prog Q R (Fin n → S.PK))
  (A : Attacker _ _ (Above (S := Values S X n) id named (Y := Y)) Prop) (q d h : ℕ), Tabled E all → (∀ pk k u, NoDraw (S.eval pk k u)) →
  A.Meets all (Law.Plain Sum.isLeft · 1) q d h → q + h ≤ r → let t := q + h
  let M := faked ((inner S X).system ((inner S X).lasting n)) (left fake); let L := toValues (S := Values S X n) id named μ
  let B := (A.through L).inside (sinking R L.V _ _ _ _)
  let D := Samples.simulator (B.inside (fromRows (below S L.V) X n)) t ((r - t) / (2 * t)) r False
  (simulator id named M fun _ => unif S.Out).delta (world (world E _ (unif S.In)) _ μ) (fun _ => μ) A.shadow ≤
    weak S n r E fake (fun i => aside L.ν (aside (fun _ => unif S.In) (D.shadow i))) + 24 * t ^ 2 / r +
    Real.pi ^ 2 * (2 * q + h) ^ 3 / (3 * Fintype.card S.In) + √(work q d h / Fintype.card S.Out) +
    E.Pr ((fun k => ¬ Injective fun i => (k i).1) <$> each n fun _ => S.keygen) + E.Pr ((¬ Injective ·) <$> fake) +
    clash (named (X := X)) M (world E _ (unif S.In)) (fun _ => unif S.Out) ∧ D.Meets Sum.isRight (Law.Plain all · 1) q d h
/-- **The bound (d) for Adv_sup,** where h counts classical hashes of inputs and requests inside and outside B. -/
def WeakOutside : Prop := ∀ (Q X : Type) (R : Q → Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] [Fintype X] [Fintype S.Out]
  [Nonempty S.Out] (n r : ℕ) (E : Env Q R) (fake : Prog Q R (Fin n → S.PK)) B, let T := (inner S X).system ((inner S X).lasting n)
  ∀ (A : Attacker _ _ (Two (Hash R (S.PK × X) S.In) (within T B).Reply) Prop) (q d h : ℕ), Tabled E all →
      (∀ pk k u, NoDraw (S.eval pk k u)) →
  A.Meets reading (Law.Plain all · 1) q d h → q + h ≤ r → let t := q + h
  let D := Samples.simulator ((A.inside (outputting T B Prop)).inside (fromRows S X n)) t ((r - t) / (2 * t)) r False
  (fakedWithin T B (left fake) fun _ => unif S.Out).delta (world E _ (unif S.In)) (fun _ => unif S.Out) A.shadow ≤
    weak S n r E fake (fun i => aside (fun _ => unif S.In) (D.shadow i)) + 24 * t ^ 2 / r +
    Real.pi ^ 2 * (2 * q + h) ^ 3 / (3 * Fintype.card S.In) +
    E.Pr ((fun k => ¬ Injective fun i => (k i).1) <$> each n fun _ => S.keygen) + E.Pr ((¬ Injective ·) <$> fake)
end Vrf.Qrom.Normal
