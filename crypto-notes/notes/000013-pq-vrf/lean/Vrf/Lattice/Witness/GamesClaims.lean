import Vrf.Lattice.Witness.AnyKeyClaims
import Vrf.Lattice.Witness.Basics
/-! # Controls and pins for late inputs, honest keys and gaps: statements -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Vrf.Core
variable (P : Params) (rule : Rule)

/-- Verify leaves out the check of the challenge. -/
@[reducible] def careless : Scheme Bytes fun _ => P.Stream := { scheme P rule with verify := verifyBy P fun _ _ => True }
/-- Prove refuses if rnd is the seed. -/
@[reducible] def sulky : Scheme Bytes fun _ => P.Stream := { scheme P rule with
  prove := fun pk k x rnd => if rnd = k.seed then pure ((none, [], none, []), k) else (scheme P rule).prove pk k x rnd }
/-- One user, who gives the seed on request. -/
abbrev open1 (S : Scheme Bytes fun _ => P.Stream) := S.system (S.lasting 1 true)

/-- Fixes the zero key, gets the input, and hands in the second blank proof if the first gives no low first byte. -/
def chooser : (careless P rule).Owner 1 Unit := fun _ => do
  let x ← call (R := (careless P rule).Fixes 1 Unit) (.inr (fun _ => zeroKey P, ()))
  let y ← left (out P (zeroKey P) (x 0) (centres P (flatClaim P 1)))
  pure fun _ => some (blank P (if y 0 < 128 then 1 else 2))
/-- **With no check, late inputs are steered:** one message and one call give a low first byte with chance 3/4, where 1/2 is allowed. -/
def Steered : Prop := let S := careless P rule; let A := chooser P rule
  Law.Calls Sum.isLeft (A ()) 1 ∧ Sends Sum.isLeft A 1 ∧ (∀ χ, let want := fun _ y => ∃ o ∈ y 0, o 0 < 128
    S.steers (rom P) χ want A = 3 / 4 ∧ S.allowed (rom P) χ want A (unif Output) = 1 / 2) ∧ ¬ Late P S.toVerifier (unif Output)
/-- Asks for the seed, and hands in the blank proof whose digits are not those of the output. -/
def liar (x : Input) : (open1 P (careless P rule)).Player (Fin 1 × Input × Bytes) := fun pk => do
  let k : Option (SecretKey P) ← call (R := Two _ (open1 P (careless P rule)).Reply) (.inr (.act (.corrupt 0)))
  let b := inputVec P (← left (hash P (pk 0) x 0 []))
  pure (0, x, blank P (if k.map (digits P <| dot P b ·.S.k) = digits P (centres P (flatClaim P 1)) then 2 else 1))
/-- **With no check, an honest key lies.** -/
def Lied : Prop := (∀ x, let A := liar P rule x; (∀ pk, Law.Calls Sum.isLeft (A pk) 1) ∧ Sends Sum.isLeft A 1 ∧
  (open1 P (careless P rule)).chance (rom P) (Scheme.lies _) A = 1 - 1 / 2 ^ 256) ∧ ¬ Truthful P (careless P rule)
/-- Asks for the seed, and names it as rnd. -/
def spoiler (x : Input) : (open1 P (sulky P rule)).Player (Fin 1 × Input × Seed) := fun _ =>
  (fun k => (0, x, k.elim 0 (·.seed))) <$> call (R := Two _ (open1 P (sulky P rule)).Reply) (.inr (.act (.corrupt 0)))
/-- **An attacker who knows the seed finds a gap that depends on it.** -/
def Spoiled : Prop := (∀ x, let A := spoiler P rule x; (∀ pk, Law.Calls Sum.isLeft (A pk) 0) ∧ Sends Sum.isLeft A 1 ∧
  (open1 P (sulky P rule)).chance (rom P) (Scheme.gaps _ fun _ _ => True) A = 1) ∧ ∀ e ≥ 2, ¬ Gapless P (sulky P rule) e

/-- The three claims speak of each attacker at the counts that it uses, with any number N of messages or requests. `Attackers` gives
such attackers. -/
def Covered : Prop := (∀ (S : Scheme Bytes fun _ => P.Stream) (q d h N : ℕ), let W (c : ℝ) := (√c + 2 * √(q * d)) ^ 2
    (∀ μ, Late P S.toVerifier μ → ∀ m M χ want ε (A : Attacker _ _ (S.Fixes m M) _), Uses A Sum.isLeft q d h N →
      (∀ x, mass χ {y | ∃ i, y i = x} ≤ ε) →
      S.steers (rom P) χ want A.shadow ≤ S.allowed (rom P) χ want A.shadow μ + W (h + 2 * m) / 2 ^ P.T + √(W h * ε)) ∧
    (Truthful P S → ∀ U A, Uses A Sum.isLeft q d h N →
      (S.system U).chance (rom P) (Scheme.lies U) A.shadow ≤ W (h + U.n + 4096 * N + 2) / 2 ^ P.T) ∧
    ∀ e, Gapless P S e → ∀ A, Uses A Sum.isLeft q d h N →
      (open1 P S).chance (rom P) (fun (g : Fin 1 × S.In × S.Aux) s => S.fails true (s.1 g.1) (s.2.1 g.1) g.2.1 g.2.2) A.shadow ≤
        W (h + N + 1) / 2 ^ e) ∧
  (UnbiasedLate P rule → Late P (scheme P rule).toVerifier (unif Output)) ∧ (NoLies P rule → Truthful P (scheme P rule)) ∧
  ∀ e, NoGaps P e → Precise P rule → Gapless P (scheme P rule) e
end Vrf.Lattice.Witness
