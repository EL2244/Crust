import Vrf.Symmetric.Rows.Statement.Schemes
import Vrf.Symmetric.Rows.Statement.UpTo
import Vrf.Vole.Gadget.Statement
/-! # The rows at the page's parameters (designs/d-symmetric/README.md, Summary and section 6) -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole Fintype AsconVrf
open Select (sharedBound)
variable {G : Type} {RG : G → Type} {t : ℕ}

/-- A circuit for each field and each basis of it over F₂. -/
abbrev Circuits (R : Direct RG t) := ∀ (K : Type) [Field K] [Algebra F2 K], (Blk ≃ₗ[F2] K) → Circuit K R.St (128 + t)
/-- lean.py: salts and digests of 256 bits, no salt sent, and 2^32 counters that pass below 2^(b − 64)/d out of 2^64. -/
def sizes (b d : ℕ) : Sizes :=
  { Salt := Cipher.Dg, Sent := Unit, D := Cipher.Dg, Key := Unit, counters := 2 ^ 32, num := 2 ^ (b - 64) / d, den := 2 ^ 64,
    covers := false, binds := false }
/-- Soundness with AES trees. -/
def aesFigure (nv : ℕ) : Effort → ℕ → ℝ
  | e@(.classical _), m => let N := e.work ((m + 1) * nv + 13); 1.001 * N / 2 ^ 128 + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000
  | e, m => let W := e.work ((m + 1) * nv + 1); W / 2 ^ 140 + sharedBound W (1.00001 / 2 ^ 128) (2 ^ 256) 12 + 1 / 2 ^ 1000
/-- Values in V take y bytes, and with proofs in P they take n bytes. -/
def Takes (V P : Type) (y n : ℕ) : Prop := Nat.card V = 2 ^ (8 * y) ∧ ∃ k, Nat.card P = 2 ^ k ∧ (k + 7) / 8 + y = n
/-- The error of hiding with AES trees: no counter serves, and the whole error for 2^64 proofs at ν = 2. -/
def Hides (P : Cipher.Params) : Prop := (Cipher.faker P).stuck ≤ 1 / 2 ^ 700 ∧
  ∀ q ≤ 2 ^ 126, Cipher.hideErr₂ P 2 q (2 ^ 64) ≤ (2 * q / 2 ^ 128) ^ 2 + 2 ^ (-35 : ℝ)
variable (R : Direct RG t) (C : Circuits R) (d y : ℕ) (ρ : (x : G) → PMF (RG x)) (ε : Option ℝ)
/-- With hashed trees at (τ, b, c): the size, uniqueness up to the binding of the key and outright if ε bounds it, correctness, and
pseudorandomness from the listing game. -/
def HashedAt (x : ℕ × ℕ × ℕ × ℕ) : Prop := ∀ Γ β, Γ = Crt.even x.1 x.2.1 → let C := C Γ.K β; let s := sizes x.2.1 d; let c := x.2.2.1
  let L := R.lean Γ C d c s (.derived ()) 1; let S := R.leanSystem Γ C d c s (.derived ()); let E := Nizk.rom (.random ρ) Pt.law
  Takes R.Val (Proof (naming (S := L.S) L.ops Stmt.name)) y x.2.2.2 ∧
  UpTo (R.frame _) S E (unif Cipher.Dg) (leanErr (nv L.S L.R)) ∧
  (∀ a ∈ ε, AnyKey (R.hashed Γ C d c s (.derived ())).toVerifier (R.outer E) ((R.frame _).truth.hashed _) (unif _)
    fun e m => leanErr (nv L.S L.R) e m + e.work (2 * m) * a) ∧
  Correct (R.hashed Γ C d c s (.derived ())) (R.outer E) (1 / 2 ^ 444) ∧
  ∀ y₀ B u n, Asks B u n → let N : ℝ := u + 2 * n * nv L.S L.R
    ((R.frame _).user S _).pseudorandom (R.outer E) (fun _ => unif _) B ≤
      (R.keyed R.offset).listing (.random ρ) (R.leanLister Γ C d c s _ y₀ B) + 1 / 2 ^ 128 + n / 2 ^ 700 + 4 * N ^ 2 / 2 ^ 256
/-- With AES trees at (τ, b) and commitments of c bytes. -/
def AesAt (c : ℕ) (x : ℕ × ℕ × ℕ) : Prop := ∀ u : Setting, u.G = Crt.even x.1 x.2.1 → u.b = x.2.1 → u.c = 8 * c → u.Wired →
  let C := C _ u.toK; let P := R.params u C d; let E := beside (.random ρ) (Cipher.ideal P)
  Takes R.Val (Proof (naming (R := P.R) (Cipher.ops P) Stmt.name)) y x.2.2 ∧
  UpTo (R.frame _) (R.aesSystem u C d) E (unif Cipher.Dg) (aesFigure (Cipher.nv P)) ∧
  (∀ a ∈ ε, AnyKey (R.ciphered u C d).toVerifier (R.outer E) ((R.frame _).truth.hashed _) (unif _)
    fun e m => aesFigure (Cipher.nv P) e m + e.work (2 * m) * a) ∧
  Correct (R.ciphered u C d) (R.outer E) (1 / 2 ^ 444) ∧ Hides P ∧
  ∀ ν y₀ B q n, 0 < ν → Finite R.In → Finite u.Lane → Asks B q n →
    ((R.frame _).user (R.aesSystem u C d) _).pseudorandom (R.outer E) (fun _ => unif _) B ≤
      (R.keyed R.offset).listing (.random ρ) (R.aesLister u C d ν y₀ B) + Cipher.hideErr₂ P ν q n
def At (hashed : List (ℕ × ℕ × ℕ × ℕ)) (aes : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ x ∈ hashed, HashedAt R C d y ρ ε x) ∧ ∀ x ∈ aes, AesAt R C d y ρ ε 17 x

/-- **Ascon's 128-bit form, the AES-sum VRF and the AES-mode VRF.** A fixed primitive binds their keys, so binding stays a term. -/
def OthersAt : Prop := ∀ In : Type,
  At (Ascon128.short In) (fun K _ _ _ => Ascon128.shortCircuit In K) 9 40 (fun _ => unif _) none [(12, 118, 17, 3867), (9, 114, 17, 3488)]
    [(11, 115, 3714), (9, 112, 3455), (7, 109, 3197)] ∧
  At (Aes.aesSum In) (fun K _ _ _ => Aes.aesSumCircuit K) 15 16 (sumLaw In) none [(17, 121, 18, 6940), (9, 115, 17, 4962)]
    [(11, 114, 5412), (7, 110, 4415)] ∧
  At (Aes.aesMode In) (fun K _ _ _ => Aes.aesModeCircuit K) 15 16 (modeLaw In) none [(14, 120, 17, 4975), (9, 115, 17, 4170)]
    [(10, 114, 4299), (7, 110, 3799)]
/-- **The set within 0.5 ms,** with the longer commitments that AES trees need there. -/
def QuickAt : Prop := ∀ In : Type,
  AesAt (Ascon128.short In) (fun K _ _ _ => Ascon128.shortCircuit In K) 9 40 (fun _ => unif _) none 19 (14, 117, 4061 + 28)
/-- **The AES-sum VRF with hashed trees, down to AES as a pseudorandom permutation.** The tester makes u calls of the proof's hashes,
v hashes of inputs, h calls of H′, n requests and l challenges. -/
def SumSecret : Prop := ∀ (In : Type) (x : In) Γ c b B (u v h n l q : ℕ), let R := Aes.aesSum In; let s := sizes b 15; let r := ()
  let C := Aes.aesSumCircuit (In := In) Γ.K; let L := R.lean Γ C 15 c s (.derived r) 1
  Priced Γ 15 c b s → 110 ≤ b → b ≤ 128 → 256 ≤ 8 * c * Γ.τ → Asks B u n → Also B Sum.isRight l h v → n + l ≤ 2 ^ 64 →
  v + u + 2 * n + l + 1 ≤ q → h ≤ q → q ≤ 2 ^ 126 → let N : ℝ := u + 2 * n * nv L.S L.R
  ((R.frame _).user (R.leanSystem Γ C 15 c s (.derived r)) _).pseudorandom (R.outer (Nizk.rom (.random (sumLaw In)) Pt.law)) (fun _ => unif _) B ≤
    prp (sumSetting In).world (sumSetting In).aes (sumLister In x u (R.leanLister Γ C 15 c s _ 0 B)) + (10 * q + 1) / 2 ^ 128 +
      n / 2 ^ 700 + 4 * N ^ 2 / 2 ^ 256
end Vrf.Symmetric.Rows
