import Vrf.Lattice.Spec.Scheme
import Vrf.Math.Leftover.Statement
/-! # Unclear claims and fragile values (Theorem 3, and step 6 of Theorem 4) -/
noncomputable section
namespace Vrf.Lattice.Claims
open Classical Common Core
variable (P : Params)

/-- A claim has a whole number of places for each scalar, and no more than the value has. -/
def Fits : Prop := P.m ∣ 8 ∧ 1 ≤ P.longest ∧ P.places P.longest ≤ P.logQ
abbrev Value := Fin P.m → ZMod P.Q
def lift (w : Value P) : Fin P.m → ℤ := fun i => (w i).val
/-- No clear claim, or a scalar within `B` of a multiple of the unit of the shortest clear claim. -/
def Fragile (B : ℝ) (w : Value P) : Prop :=
  ∀ claim ∈ claimOf P (lift P w), ∃ i, ∃ t : ℤ, |((lift P w i - t * P.unit claim.length : ℤ) : ℝ)| ≤ B
/-- J(2G + 1)·2^(β - P) for a claim of n bytes. -/
def one (n : ℕ) : ℚ := J * (2 * P.G + 1) * 2 ^ P.β / 2 ^ P.places n
/-- The bound on the chance of a fragile value. Lengths with 2^P ≤ 2G·J·2^β are never clear. -/
def fragile (B : ℚ) : ℚ := P.m * one P P.longest + ∑ n ∈ .Icc 1 P.longest,
  if 2 ^ P.places n ≤ 2 * P.G * J * 2 ^ P.β then 0 else min 1 (P.m * one P (n - 1)) * (P.m * (2 * B + 1) * 2 ^ P.places n / P.Q)

/-- **A clear claim has the digits of the value,** and passes step 2 of Verify. -/
def Digits : Prop := ∀ P, Fits P → ∀ w : Fin P.m → ℤ, (∀ i, 0 ≤ w i ∧ w i < P.Q) → ∀ claim ∈ claimOf P w,
  ClaimOk P claim ∧ digits P (centres P claim) = digits P w ∧
  ∀ i, let U : ℤ := P.unit claim.length; centres P claim i - U / 2 ≤ w i ∧ w i < centres P claim i - U / 2 + U
/-- **Unclear claims.** -/
def Unclear : Prop := ∀ P, Fits P →
  (∀ n ≤ P.longest, mass (unif (Value P)) {w | ¬ Clear P (prefixClaim P (lift P w) n)} ≤ (P.m * one P n : ℚ)) ∧
  mass (unif (Value P)) {w | claimOf P (lift P w) = none} ≤ (P.m * one P P.longest : ℚ)
/-- **Near values have one claim and the same digits,** unless the second is fragile. -/
def Steady : Prop := ∀ P, Fits P → ∀ (B : ℝ) (w w' : Value P), Leftover.Near B w w' → ¬ Fragile P B w' →
  claimOf P (lift P w) = claimOf P (lift P w') ∧ digits P (lift P w) = digits P (lift P w')
/-- **Fragile values are rare.** -/
def Rare : Prop := ∀ P, Fits P → ∀ B : ℚ, 0 ≤ B → mass (unif (Value P)) {w | Fragile P B w} ≤ fragile P B

/-! ## Numbers -/
/-- The proof's modulus Q′ = 2^logD·q and its bound E on the noise. -/
structure Step6 where (P : Params) (logD E : ℕ)
namespace Step6
variable (S : Step6)
def Q' : ℕ := 2 ^ S.logD * S.P.q
/-- Q/Q′ = g/q. -/
def g : ℕ := 2 ^ (S.P.logQ - S.logD)
def M : ℕ := (256 * S.P.n6 + S.P.m) * (S.logD + bits S.P.q) + 8 * S.P.T
/-- E·Q/Q′. -/
def B : ℚ := S.E * S.g / S.P.q
/-- The premises of the lemmas on rescaling, subset sums within 2^-(4T + 1) of uniform, a tail of at most 2^-lucky, and a fragile value with a
chance of at most 2^(-twice/2). -/
def Holds (lucky twice : ℕ) : Prop := Fits S.P ∧ S.Q' * S.g = S.P.Q * S.P.q ∧ 1 / 2 + (S.P.q / S.g : ℝ) ≤ 9 / 16 ∧ (1 ≤ S.E ∧ 0 < S.M) ∧
  S.Q' ^ (256 * S.P.n6 + S.P.m) * 2 ^ (2 * (4 * S.P.T)) ≤ 2 ^ S.M ∧
  Leftover.tail S.P.m (S.P.n6 * 256) (2 / 3) (S.M / 3) (9 / 16) S.E ≤ 1 / 2 ^ lucky ∧ fragile S.P S.B ^ 2 ≤ 1 / 2 ^ twice
end Step6
/-- The four sets, at the modulus of Theorem 4 and at the one smaller by 2^12. -/
def Numbers : Prop :=
  Step6.Holds ⟨cat1, 144, 11180⟩ 149 204 ∧ Step6.Holds ⟨cat1, 132, 10830⟩ 149 180 ∧
  Step6.Holds ⟨cat3, 140, 15390⟩ 212 212 ∧ Step6.Holds ⟨cat3, 128, 14900⟩ 212 188 ∧
  Step6.Holds ⟨cat5, 148, 20480⟩ 276 210 ∧ Step6.Holds ⟨cat5, 136, 19860⟩ 276 186 ∧
  Step6.Holds ⟨tight, 172, 13220⟩ 149 259 ∧ Step6.Holds ⟨tight, 160, 12860⟩ 149 235 ∧
  Step6.M ⟨cat1, 144, 0⟩ = 1771264 ∧ Step6.M ⟨tight, 172, 0⟩ = 2479984
/-- No clear claim: 2^-132.5, 2^-194.5, 2^-258.5 and 2^-156.5. -/
def NoClaim : Prop := (cat1.m * one cat1 cat1.longest) ^ 2 ≤ 1 / 2 ^ 265 ∧ (cat3.m * one cat3 cat3.longest) ^ 2 ≤ 1 / 2 ^ 389 ∧
  (cat5.m * one cat5 cat5.longest) ^ 2 ≤ 1 / 2 ^ 517 ∧ (tight.m * one tight tight.longest) ^ 2 ≤ 1 / 2 ^ 313
end Vrf.Lattice.Claims
