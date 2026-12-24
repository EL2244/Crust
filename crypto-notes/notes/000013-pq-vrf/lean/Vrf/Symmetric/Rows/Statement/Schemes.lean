import Vrf.Symmetric.Rows.Statement.Binds
import Vrf.Symmetric.Rows.Statement.Side
import Vrf.Symmetric.Rows.Statement.Games
import Vrf.Symmetric.Rows.Statement.Size
import Vrf.Symmetric.Statement.AsconAnyKey
import Vrf.Symmetric.Statement.AsconSecret
/-! # The VRF of a row, with hashed trees and with AES trees

designs/d-symmetric/proofs.md, section 6. The salt hashes (pk, x, y), and outputs have 256 bits. The hashes of the key and
of inputs are oracles of their own. These proofs have a third hash at every degree. -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole Fintype AsconVrf
open Select (chainBound sharedBound)
variable {G Q : Type} {RG : G → Type} {A : Q → Type} {t : ℕ} (R : Direct RG t)

/-- H′ beside the other oracles. -/
abbrev Direct.outer (E : Env Q A) : Env (Q ⊕ (R.PK × R.In) × R.Val) (Two A fun _ => Cipher.Dg) := beside E (.random fun _ => unif Cipher.Dg)
/-- A tester makes u calls of the proof's oracles and n requests for outputs or proofs. -/
def Asks {Z J M N α I : Type} {B : ((G ⊕ Z) ⊕ J) ⊕ M ⊕ N → Type} (p : I → Prog _ B α) (u n : ℕ) : Prop :=
  ∀ i, Law.Calls (below Sum.isRight) (p i) u ∧ Law.Calls onRequest (p i) n
/-- It also makes l challenges, h calls of H′ and v calls of G that o marks. -/
def Also {Z J M N α I : Type} {B : ((G ⊕ Z) ⊕ J) ⊕ M ⊕ N → Type} (p : I → Prog _ B α) (o : G → Bool) (l h v : ℕ) : Prop :=
  ∀ i, Law.Calls onChallenge (p i) l ∧ Law.Calls onOuter (p i) h ∧ Law.Calls (below (Sum.elim o fun _ => false)) (p i) v
/-- Reading a key costs b calls that o marks, and hashing an input c. -/
def Row.Costs {ℓ : ℕ} (R : Row RG ℓ) (o : G → Bool) (b c : ℕ) : Prop :=
  (∃ a, Law.Calls o R.keygen a) ∧ (∀ pk, Law.Calls o (R.read pk) b) ∧ ∀ pk x, Law.Calls o (R.point pk x) c
/-- The chance that the offset of a new key is zero. -/
def Direct.zero (E : Env G RG) : ℝ := E.Pr ((R.offset ·.2 = 0) <$> R.keygen)

/-! ## Hashed trees (lean.py) -/
section
variable (Γ : Gadget) (C : Circuit Γ.K R.St (128 + t)) (d c : ℕ) (s : Sizes) (co : Coins s.Key s.Sent) (g : ℕ)
@[reducible] def Direct.lean : LeanForm :=
  { G := Γ, Tail := Fin t, Pad := Empty, Com := Bits (Fin (8 * c)), dm := Size.dm d, ln := 4, z := s, co, t := g, Head := Fin 128,
    R := C.rel, sa := .hashed }
abbrev Direct.leanSystem := hashSystem (R.lean Γ C d c s co 0) ((), fun _ _ => ()) Stmt.name
/-- **The VRF.** -/
abbrev Direct.hashed := (R.frame _).scheme (R.leanSystem Γ C d c s co) Cipher.Dg
/-- The reduction to the listing game, which runs the proof's oracles itself. A query stands for one guess. -/
def Direct.leanLister (y₀ : R.Val) (B : ((R.frame _).user (R.leanSystem Γ C d c s co) Cipher.Dg).Tester) :
    (R.keyed R.offset).values.guessing.Player (List Blk) := let L := R.lean Γ C d c s co 1; fun pk => hold (.random Pt.law)
  ((R.frame _).reduction _ (leanHiding L ((), fun _ _ => ())) hashedSubjects dress .none False y₀ (unif _) B pk)
end
/-- A set (τ, b, bytes of a commitment) among which lean.price chooses, with salts and digests of 256 bits. -/
structure Priced (Γ : Gadget) (d c b : ℕ) (s : Sizes) : Prop where
  (set : (Γ.τ, b, c) ∈ Count.sets) (depth : ∀ i, Γ.n i + 1 = Count.depth Γ.τ b i) (lead : ∀ i, Γ.lead i) (exact : Γ.Exact)
  (field : card Γ.K = 2 ^ 128) (salt : card s.Salt = 2 ^ 256) (digest : card s.D = 2 ^ 256) (degree : 2 ≤ d)
  (ground : d * s.num * 2 ^ 128 ≤ s.den * 2 ^ b)
/-- Soundness, where each of m claims costs nv calls. -/
def leanErr (nv : ℕ) : Effort → ℕ → ℝ
  | e@(.classical _), m => let N := e.work ((m + 1) * nv); 1.03 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256
  | e, m => let W := e.work ((m + 2) * nv); W / 2 ^ 134 + chainBound W (1 / 2 ^ 128) (2 ^ 256) 4
/-- A claim on each row with an exact circuit of degree d. At d = 2 all constraints are in the line check. -/
def EachLean (P : ∀ {G : Type} {RG : G → Type} {t : ℕ} (R : Direct RG t) (Γ : Gadget), Circuit Γ.K R.St (128 + t) → (d c b : ℕ) →
    (s : Sizes) → Env G RG → Prop) : Prop :=
  ∀ (G : Type) (RG : G → Type) (t : ℕ) (R : Direct RG t) (Γ : Gadget) (C : Circuit Γ.K R.St (128 + t)) d c b s (E : Env G RG),
    R.Exact C (Size.dm d + 1) → R.Opens → Priced Γ d c b s → Whole E → P R Γ C d c b s E
/-- **Uniqueness and unbiasability under any key,** if the key binds at ε. -/
def LeanAnyKey : Prop := EachLean fun R Γ C d c _ s E => ∀ co o n ε, R.Binds E o n ε → let L := R.lean Γ C d c s co 0
  AnyKey (R.hashed Γ C d c s co).toVerifier (R.outer (Nizk.rom E Pt.law)) ((R.frame _).truth.hashed _) (unif _)
    fun e m => leanErr (nv L.S L.R) e m + e.work (n * m) * ε
/-- The same with no premise on the key, for the core scheme of values: the chance of two openings is a term. -/
def LeanUnique : Prop := EachLean fun R Γ C d c _ s E => ∀ co (e : Effort) m B, e.Fits Qrom.all (B ()) → Short m B →
  let L := R.lean Γ C d c s co 0; let S := R.leanSystem Γ C d c s co; let W := Nizk.rom E Pt.law
  ((R.frame _).core S).wrong W (R.frame _).truth B ≤ leanErr (nv L.S L.R) e m + (R.frame _).ambiguous S W B
/-- **Correctness.** -/
def LeanCorrect : Prop := EachLean fun R Γ C d c _ s E => ∀ co,
  Correct (R.hashed Γ C d c s co) (R.outer (Nizk.rom E Pt.law)) (2 ^ 256 * (1 - valid Γ s fun _ => True) ^ s.counters)
/-- **Pseudorandomness** from the listing game, with coins from the offset. -/
def LeanSecret : Prop := EachLean fun R Γ C d c _ s E => ∀ r y₀ B u n, Asks B u n → 256 ≤ 8 * c * Γ.τ →
  let L := R.lean Γ C d c s (.derived r) 1; let N : ℝ := u + 2 * n * nv L.S L.R
  ((R.frame _).user (R.leanSystem Γ C d c s (.derived r)) _).pseudorandom (R.outer (Nizk.rom E Pt.law)) (fun _ => unif _) B ≤
    (R.keyed R.offset).listing E (R.leanLister Γ C d c s _ y₀ B) + R.zero E + n * L.faker.stuck + 4 * N ^ 2 / 2 ^ 256

/-! ## AES trees (lean.c) -/
section
variable (u : Setting) (C : Circuit u.G.K R.St (128 + t)) (d : ℕ)
/-- The constraints in any order. -/
@[reducible] def Direct.params : Cipher.Params :=
  { u with tl := t, dm := Size.dm d, nq := card C.rel.NQ, nh := card C.NH, thr := 2 ^ (u.b - 64) / d, St := R.St, Y := R.Val,
           quad := fun s n x => C.rel.quad s () ((equivFin _).symm n) (Sum.elim x Empty.elim),
           high := fun s n x => C.high s ((equivFin _).symm n) (wires x), shown := (·.y) }
abbrev Direct.aesSystem := AsconVrf.aesSystem (R.params u C d) Stmt.name 0
/-- **The VRF.** -/
abbrev Direct.ciphered := (R.frame _).scheme (R.aesSystem u C d) Cipher.Dg
/-- The reduction to the listing game. A query stands for 2 ν guesses at the offset, and a salt for a guess at a value. -/
def Direct.aesLister (ν : ℕ) (y₀ : R.Val) (B : ((R.frame _).user (R.aesSystem u C d) Cipher.Dg).Tester) :
    (R.keyed R.offset).values.guessing.Player (List Blk) := let P := R.params u C d; fun pk => hold (Cipher.ideal P)
  ((R.frame _).reduction _ (Cipher.system₂ P (2 * ν)) saltSubjects dress (wary P) True y₀ (unif _) B pk)
end
/-- A claim on each row with an exact circuit, at parameters that meet the premises of Theorems B and C. -/
def EachAes (P : ∀ {G : Type} {RG : G → Type} {t : ℕ} (R : Direct RG t) (u : Setting), Circuit u.G.K R.St (128 + t) → ℕ →
    ((x : G) → PMF (RG x)) → Prop) : Prop :=
  ∀ (G : Type) (RG : G → Type) [∀ x, Fintype (RG x)] (t : ℕ) (R : Direct RG t) (u : Setting) (C : Circuit u.G.K R.St (128 + t)) d ρ,
    R.Exact C (Size.dm d + 1) → R.Opens → (R.params u C d).Ok → u.G.Exact → P R u C d ρ
/-- Soundness, where a first message fixes at most n points except for a share β of the ciphers. -/
def aesErr (P : Cipher.Params) (n β : ℝ) : Effort → ℕ → ℝ
  | e@(.classical _), m => let N := e.work ((m + 1) * Cipher.nv P + 13); N * (Cipher.err P n + β) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000
  | e, m => let W := e.work ((m + 1) * Cipher.nv P + 1); W * β + sharedBound W (Cipher.err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000
/-- **Uniqueness and unbiasability under any key,** if the key binds at ε. -/
def AesAnyKey : Prop := EachAes fun R u C d ρ => let P := R.params u C d
  ∀ o k ε n β, 0 ≤ β → R.Binds (.random ρ) o k ε → P.Sound → Aes.Holds u.G (2 ^ u.c) n β →
  AnyKey (R.ciphered u C d).toVerifier (R.outer (beside (.random ρ) (Cipher.ideal P))) ((R.frame _).truth.hashed _) (unif _)
    fun e m => aesErr P n β e m + e.work (k * m) * ε
/-- The same with no premise on the key, for values. -/
def AesUnique : Prop := EachAes fun R u C d ρ => let P := R.params u C d; let S := R.aesSystem u C d; let W := beside (.random ρ) (Cipher.ideal P)
  ∀ n β, 0 ≤ β → P.Sound → Aes.Holds u.G (2 ^ u.c) n β → ∀ (e : Effort) m B, e.Fits Qrom.all (B ()) → Short m B →
  ((R.frame _).core S).wrong W (R.frame _).truth B ≤ aesErr P n β e m + (R.frame _).ambiguous S W B
/-- **Pseudorandomness** from the listing game. -/
def AesSecret : Prop := EachAes fun R u C d ρ => let P := R.params u C d
  ∀ ν y₀ B q n, 0 < ν → Finite R.St → Finite R.Val → Finite u.Lane → Asks B q n →
  ((R.frame _).user (R.aesSystem u C d) _).pseudorandom (R.outer (beside (.random ρ) (Cipher.ideal P))) (fun _ => unif _) B ≤
    (R.keyed R.offset).listing (.random ρ) (R.aesLister u C d ν y₀ B) + Cipher.hideErr₂ P ν q n
/-- **Correctness.** -/
def AesCorrect : Prop := EachAes fun R u C d ρ => let P := R.params u C d; P.thr ≤ 2 ^ 64 →
  Correct (R.ciphered u C d) (R.outer (beside (.random ρ) (Cipher.ideal P)))
    (2 ^ 256 * (1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card u.G.Chal)) ^ 2 ^ 32)

/-- **What the reductions spend.** -/
def Budgets : Prop := ∀ (G : Type) (RG : G → Type) (t : ℕ) (R : Direct RG t) o b c y₀ q n l h v, R.Costs o b c →
  (∀ Γ C d e s co B, Asks B q n → Also B o l h v → Budget (R.leanLister Γ C d e s co y₀ B) o (v + 2 * b + (q + n) * c) (n + l) h q) ∧
  ∀ u C d ν B, Asks B q n → Also B o l h v → Budget (R.aesLister u C d ν y₀ B) o (v + 2 * b + (q + n) * c) (n + l) (h + q)
    (2 * ν * (q + n * Cipher.nv (R.params u C d)))
end Vrf.Symmetric.Rows
