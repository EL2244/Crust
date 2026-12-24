import Vrf.Lattice.Spec.Scheme
import Vrf.Lattice.Statement.Binding
/-! # Uniqueness and unbiasability (proofs.md, section 1) -/
noncomputable section
namespace Vrf.Lattice
open Classical Common Quantum Core
variable (P : Params)

/-- The verifier's decoder under the first six layers. -/
def decoder (K : Head P) : Binding.Decoder 256 P.n6 P.T (Fin P.body → Fin 256) := fun body j =>
  let r := (decode P.tables K (List.ofFn body)).1; (r.1 j, fan K (low r.1) r.2.2 j)
/-- **Lemma 2** as the hash draws A_7: for any first six layers, the share of exceptions is at most 2^-e. -/
def Exceptions (e : ℕ) : Prop := ∀ K : Head P,
  mass (unif P.Stream) {s | Binding.Loose (decoder P K) P.q P.Δ (Mat.draw 1 P.bind P.n6 P.q s 0)} ≤ 1 / 2 ^ e
/-- The true digits of (pk, x). They read XOF(0, ·), XOF(2, ·) and H(0, ·). -/
def trueDigits (pk : Bytes) (x : Input) : Hashing P Bytes := do
  let K := Head.read P (← shared P) pk
  let K7 := Binding.read P (← xof P 2 (pk.take (P.offset 6))) pk
  let b := inputVec P (← hash P pk x 0 [])
  pure (top P (dot P b (Binding.ratio (decoder P K) J P.q P.Δ (K7.t 0) (K7.A 0))))
/-- The true output. A string of the wrong length has none. -/
def trueOutput (pk : Bytes) (x : Input) : Hashing P (Option Output) :=
  if pk.length = P.offset 7 then do some <$> output <$> hash P pk x 2 (← trueDigits P pk x) else pure none
/-- An attacker with no honest party: q quantum queries in d rounds and h classical ones. -/
def AnyKey (α : Type) (claim : (Unit → Hashing P α) → (q d h : ℕ) → Prop) : Prop :=
  ∀ (A : Attacker Unit Bytes (fun _ => P.Stream) α) q d h, A.Caps (fun _ => true) 1 q d h → claim A.shadow q d h
variable (rule : Rule)

/-- **Theorem 1.** The attacker hands in up to l claims. Of the verifier's calls, two for each claim count. -/
def Unique : Prop := ∃ plain, AnyKey P (List (scheme P rule).Claim) fun A q d h => ∀ l : ℕ, Short l A →
  (scheme P rule).wrong (rom P) ⟨trueOutput P, plain⟩ A ≤ work q d (h + 2 * l) / 2 ^ P.T
/-- So two outputs for one key and input are as hard. -/
def NoForks : Prop := AnyKey P _ fun A q d h => (scheme P rule).forks (rom P) A ≤ work q d (h + 4) / 2 ^ P.T
/-- **Theorem 2:** the true outputs of distinct pairs are independent and uniform. -/
def Independent : Prop := ∀ (n : ℕ) (y : Fin n → Bytes × Input), Function.Injective y → (∀ i, (y i).1.length = P.offset 7) →
  (rom P).law (each n fun i => trueOutput P (y i).1 (y i).2) = (unif (Fin n → Output)).map fun o i => some (o i)
/-- An owner who chooses keys and inputs, against sets of density ε. The error of Theorem 1 does not arise. -/
def Unbiased : Prop := AnyKey P _ fun A q d h => ∀ (T : Bytes → Input → Set Output) (ε : ℝ),
  (∀ pk x, mass (unif Output) (T pk x) ≤ ε) →
  (scheme P rule).hits (rom P) T A ≤ work q d (h + 1) * ε
/-- Keys fixed before the inputs, where no string is among the inputs with a chance above ε = 2^-γ. One input for all
keys is the case that χ draws a constant list. -/
def Late (S : Verifier Bytes fun _ => P.Stream) (μ : PMF S.Out) : Prop := ∀ (m : ℕ) (N : Type) (χ : PMF (Fin m → S.In)) want (ε : ℝ)
  (A : Attacker Unit _ (S.Fixes m N) (Fin m → Option S.Proof)) (q d h : ℕ), A.Caps Sum.isLeft 1 q d h →
  (∀ x, mass χ {y | ∃ i, y i = x} ≤ ε) →
  S.steers (rom P) χ want A.shadow - S.allowed (rom P) χ want A.shadow μ ≤ work q d (h + 2 * m) / 2 ^ P.T + √(work q d h * ε)
def UnbiasedLate : Prop := Late P (scheme P rule).toVerifier (unif Output)
end Vrf.Lattice
