import Vrf.Lattice.Statement.Laws
import Vrf.Math.Negacyclic.Statement
/-! # Completeness (proofs.md, section 5). `Correct` in Statement/Moves.lean is the first sentence of Theorem 3. -/
noncomputable section
namespace Vrf.Lattice
open Classical Common Core Quantum
variable (P : Params)

/-- The chance that an exact attempt on a uniform challenge gives a body. -/
def rate {P : Params} (K : Head P) (K7 : Binding P) (b : Vec P.n6) (claim : Bytes) : ℝ :=
  mass ((ends P).map (judge K K7 b claim)) {v | v.body.isSome}
/-- For any secrets, and but for a share 2^-300 of the matrices and of b, the rate is at least r under every admissible claim. -/
def Succeeds (r : ℝ) : Prop := ∀ S : Secrets P, mass (do pure (← sharedLaw P, ← bindingLaw P, ← inputLaw P))
  {u | ∃ claim, ClaimOk P claim ∧ rate (.make u.1 S) (.make u.2.1 S) u.2.2 claim < r} ≤ 2⁻¹ ^ 300
/-- An input has no clear claim with a chance at most 2^-e, over the key and b. -/
def Unclear (e : ℝ) : Prop :=
  mass (do pure (← Streams.idealSecrets P, ← inputLaw P)) {u | claimOf P (dot P u.2 u.1.k) = none} ≤ 2⁻¹ ^ e
/-- The same for each key, unless every element of k is divisible by (1 + X)^(257 - m) modulo 2. Such keys are a share 2^-5000 at most. -/
def UnclearAt (e : ℝ) : Prop :=
  (∀ k, ¬ Math.Negacyclic.Deep P.m k → mass (inputLaw P) {b | claimOf P (dot P b k) = none} ≤ 2⁻¹ ^ e) ∧
  mass (Streams.idealSecrets P) {S | Math.Negacyclic.Deep P.m S.k} ≤ 2⁻¹ ^ 5000
/-- None of the exceptions holds: the key is short, b has a clear claim, the rate is at least r under every admissible claim, and the
heaviest value of the binding cells keeps the bound of `Tags`. -/
def Regular {P : Params} (r : ℝ) (t : ℕ) (k : SecretKey P) (b : Vec P.n6) : Prop := k.S.Short P.a ∧ claimOf P (dot P b k.S.k) ≠ none ∧
  (∀ claim, ClaimOk P claim → r ≤ rate k.K k.K7 b claim) ∧ heaviest k.K k.K7 ≤ 2⁻¹ ^ ((t - 170) / 2)
/-- The chance of an event of an honest key, the vector b of the input x and the proof that Prove returns. -/
def proving (rule : Rule) (x : Input) (rnd : Seed) (E : SecretKey P → Vec P.n6 → Option Bytes → Prop) : ℝ := (rom P).Pr do
  let k ← keygen P; let b := inputVec P (← hash P k.1 x 0 []); let p ← prove rule k.2 x rnd; pure (E k.2 b p.1)
/-- For each key and b outside the exceptions, the 4,096 attempts of Prove all fail with a chance at most 2^-e. So Prove fails outside
the exceptions with that chance at most, and the exceptions together have a chance at most 2^-f. -/
def Exhausted (r : ℝ) (t e f : ℕ) : Prop := ∀ rule, Precise P rule → ∀ x rnd,
  (∀ (k : SecretKey P) b, k.S.s0.inner k.S.s0 = P.weight → Regular r t k b → ∀ claim ∈ claimOf P (dot P b k.S.k),
    (rom P).Pr ((·.1 = none) <$> untilBody (attempt rule k x rnd b claim) (List.range 4096)) ≤ 1 / 2 ^ e) ∧
  proving P rule x rnd (fun k b p => Regular r t k b ∧ p = none) ≤ 1 / 2 ^ e ∧
  proving P rule x rnd (fun k b _ => ¬ Regular r t k b) ≤ 1 / 2 ^ f
/-- **Theorem 3.** For any input and any rnd, Prove fails with a chance at most 2^-e. -/
def Complete (e : ℕ) : Prop := ∀ rule, Precise P rule → ∀ x rnd, (scheme P rule).gapAt (rom P) x rnd ≤ 1 / 2 ^ e
/-- An attacker who may ask for the seed chooses the input and rnd. -/
def Gapless (S : Scheme Bytes fun _ => P.Stream) (e : ℕ) : Prop := let U := S.lasting 1 true
  ∀ (A : Attacker _ _ (Two _ (S.system U).Reply) _) (q d h N : ℕ), A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow N →
    (S.system U).chance (rom P) (Scheme.gaps U fun _ _ => True) A.shadow ≤ work q d (h + N + 1) / 2 ^ e
def NoGaps (e : ℕ) : Prop := ∀ rule, Precise P rule → Gapless P (scheme P rule) e
/-- The same game, with the bound in two terms. The term 2^-c, for the exceptions of the key alone, does not grow with the work. -/
def GaplessBut (S : Scheme Bytes fun _ => P.Stream) (c f : ℝ) : Prop := let U := S.lasting 1 true
  ∀ (A : Attacker _ _ (Two _ (S.system U).Reply) _) (q d h N : ℕ), A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow N →
    (S.system U).chance (rom P) (Scheme.gaps U fun _ _ => True) A.shadow ≤ 2⁻¹ ^ c + work q d (h + N + 1) * 2⁻¹ ^ f
def NoGapsBut (c f : ℝ) : Prop := ∀ rule, Precise P rule → GaplessBut P (scheme P rule) c f
end Vrf.Lattice
