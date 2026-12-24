import Vrf.Lattice.Statement
/-! # Controls for Theorems 1 and 2: statements -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Core
variable (P : Params)

def zeroKey : Bytes := List.replicate (P.offset 7) 0
/-- The longest claim with each byte `a`, and the proof with this claim and a zero body. -/
def flatClaim (a : Fin 256) : Bytes := List.replicate P.longest a
def blank (a : Fin 256) : Bytes := List.replicate P.body 0 ++ flatClaim P a
/-- Anyone passes steps 1 to 4 of Verify: the zero body gives c = -8, and two admissible claims name different digits. -/
def Blanks : Prop := KeyOk P (zeroKey P) ∧
  (∀ K : Head P, let r := decode P.tables K (List.replicate P.body 0); r.2 = 0 ∧ ∀ j, r.1.1 j = -8) ∧
  ClaimOk P (flatClaim P 1) ∧ ClaimOk P (flatClaim P 2) ∧ digits P (centres P (flatClaim P 1)) ≠ digits P (centres P (flatClaim P 2))
/-- Verify, where `test` compares c with the challenge. -/
def verifyBy (test : (c ch : Fin P.T → ℤ) → Prop) (pk : Bytes) (x : Input) (proof : Bytes) : Hashing P (Option Output) :=
  let body := proof.take P.body; let claim := proof.drop P.body
  if KeyOk P pk ∧ ClaimOk P claim then do
    let K := Head.read P (← shared P) pk
    let ((c, _, z), M) := decode P.tables K body
    if M = 0 then do
      let K7 := Binding.read P (← xof P 2 (pk.take (P.offset 6))) pk
      let b := inputVec P (← hash P pk x 0 [])
      let s ← hash P pk x 1 (firstMessage K7 b claim c (fan K (low c) z))
      if test c (challenge s) then some <$> out P pk x (centres P claim) else pure none
    else pure none
  else pure none
variable (rule : Rule)
/-- **The check of the challenge is needed.** With no check, an attacker with no query forks, far above the bound of `NoForks`. -/
def Unchecked : Prop := verifyBy P (fun c ch => ∀ j, c j % 2 = ch j) = verify P ∧ work 0 0 4 / 2 ^ P.T < 2⁻¹ ∧ ∀ x,
  ({ (scheme P rule).toVerifier with verify := verifyBy P fun _ _ => True } : Verifier _ _).forks (rom P)
    (fun _ => pure ((zeroKey P, x, blank P 1), blank P 2)) = 1 - 1 / 2 ^ 256
/-- **Guessing the challenge attains Theorem 1** within a factor 8: two claims at each of n inputs, where the bound is 4n/2^T. -/
def Guessing : Prop := ∀ plain (n : ℕ) (x : Fin n → Input), Function.Injective x → 2 * n ≤ 2 ^ P.T →
  let A (_ : Unit) : Hashing P (List (scheme P rule).Claim) :=
    pure ((List.finRange n).flatMap fun i => [(zeroKey P, x i, blank P 1), (zeroKey P, x i, blank P 2)])
  Short (2 * n) A ∧ work 0 0 (0 + 2 * (2 * n : ℕ)) / 2 ^ P.T ≤ 8 * (scheme P rule).wrong (rom P) ⟨trueOutput P, plain⟩ A
/-- The true output is no constant. -/
def Varies : Prop := ∀ pk x x', pk.length = P.offset 7 → x ≠ x' →
  (rom P).Pr (do pure ((← trueOutput P pk x) = (← trueOutput P pk x'))) = 1 / 2 ^ 256
/-- **Under an honest key the true output is that of Evaluate,** but for a gap and the bound of Theorem 1 at one honest run. -/
def TrueIsHonest : Prop := ∀ x rnd,
  (rom P).Pr (do let k ← keygen P; pure ((← trueOutput P k.1 x) ≠ some (← evaluate P k.2 x))) ≤
    (scheme P rule).gapAt (rom P) x rnd + (8 + 8193 + 2) / 2 ^ P.T
end Vrf.Lattice.Witness
