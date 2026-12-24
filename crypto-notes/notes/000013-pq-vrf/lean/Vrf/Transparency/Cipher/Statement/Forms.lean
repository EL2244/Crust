import Vrf.Transparency.Cipher.Statement.Numbered
import Vrf.Transparency.Quantum.Statement.Histories
import Vrf.Transparency.Quantum.Statement.Links
import Vrf.Transparency.Quantum.Statement.HiddenLifts
/-! # The directories against quantum queries, at ref.py's sizes, on hashed trees and on AES trees -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Core Vrf.Qrom Vrf.Math Transparency.Lists Nets

/-- A proof system with its simulator, its oracles, whether proofs are stored, and its two errors. -/
structure Suite {S W : Type} (rel : S → W → Prop) : Type 1 where
  (Z P K : Type) (V : Z → Type) (Γ : System rel V P K) (T : Tester S W P V) (E₀ : Env Z V) (keep : Bool)
  (sound : (q d h : ℕ) → ℝ) (hide : (q d h n : ℕ) → ℝ)
section
variable (F : Whole) {Key Pub U Y S I : Type} {C : Keys F.G.K Key Pub U Y} {rel : S → Key × Key → Prop}
/-- Hashed trees with digests or with a running transcript, and trees from one ideal cipher with 96-bit salts and leaves of at
most 256 blocks. These either store their proofs, or send a fresh number of 128 bits with each. -/
inductive Form (J : I → Job C rel) : Type 1
  | digests
  | running (w : (i : I) → Writes F (((J i).live F).lists C))
  | trees (K : Blocks F) (a : (i : I) → Laid K (J i)) (salt : card K.B = 2 ^ 96) (short : ∀ i, (a i).blocks ≤ 256)
  | numbered (K : Blocks F) (a : (i : I) → Laid K (Job.numbered (J i) (Bits (Fin 128)))) (salt : card K.B = 2 ^ 96)
      (short : ∀ i, (a i).blocks ≤ 256)
variable {F} in
/-- The system of each form for proofs of at most `r` rounds, whose verifier on hashed trees makes `v = 90,752 + 2r` calls. -/
def Form.suite [Fintype I] {J : I → Job C rel} (e : C.Exact (F.dm + 1)) (r : ℕ) : Form F J → Suite rel
  | .digests => let v := 90752 + 2 * r
    ⟨_, _, _, _, directory F e J, digestTester F e J, .random (directoryLaw F e J), false,
      fun q d h => let W := work q d (h + 2 * v); card I * (W / 2 ^ 129 + Select.chainBound W (3 / 2 ^ 128) (2 ^ 256) (r + 4)),
      fun q d h n => card I * (hideErr F.faker.stuck (work q d h) n + chained (r + 3) (2 ^ 256) (work q d h) n)⟩
  | .running w => let v := 90752 + 2 * r
    ⟨_, _, _, _, Post.running F e J w, runningTester F e J w, .random (runningLaw F e J w), false,
      fun q d h => card I * (3 * work q d (h + 2 * v) / 2 ^ 128), fun q d h n => card I * hideErr F.faker.stuck (work q d h) n⟩
  | .trees _ a .. => let k := 256 * (90752 + 2 * r); let A i := (a i).part e
    ⟨_, _, _, _, Part.system A, Part.tester A, Part.env A (cipher F), true,
      fun q d h => card I * (3 * work q d (h + 2 * k) / 2 ^ 128), fun q d h n => card I * cipherErr F.faker.stuck (work q d (h + n * k)) n⟩
  | .numbered _ a .. => let k := 256 * (90752 + 2 * r); let A i := (a i).part e
    ⟨_, _, _, _, unnumbered (Part.system A), (Part.tester A).unnumbered, Part.env A (cipher F), false,
      fun q d h => card I * (3 * work q d (h + 2 * k) / 2 ^ 128),
      fun q d h n => card I * cipherErr F.faker.stuck (work q d (h + n * k)) n + n ^ 2 / 2 ^ 128⟩
end
/-- ref.py's two sets, with `c` counters, labels whose hash covers the commitments, and `b` bits for a digest or a transcript. -/
abbrev asconSet (c b : ℕ) := covering (padded 8 9 106 c 1) b
abbrev aesSet (c b : ℕ) := covering (padded 14 10 109 c 1) b

section
variable {G X U Y Key Pub : Type} {R : G → Type} (L : Labelling R U Y Key Pub) (Ψ : Suite L.rel)
/-- One root gives one answer, for a server with `q` quantum queries in `d` rounds and `h` classical ones to the oracles of the
proofs, with the error `ε` for false statements. -/
def AnswersAt (q d h : ℕ) (ε : ℝ) : Prop := ∀ (G Pk D N : Type) (R : G → Type) (E : Env G R) (pub : Pk → Pub) (T : Merkle.Tree Pk Y D N) B,
  Core.Whole E → Counted all Sum.isRight 1 q d h B → let W := Core.beside E Ψ.E₀
  Agreement.Twice.forks L pub T Ψ.Γ W B ≤ ε + doubles L.opens W (Twice.namer pub B) + W.Pr ((·.isSome) <$> Twice.collider T B)
/-- Entries stay across audited epochs and rotations. -/
def StaysAt (q d h : ℕ) (ε : ℝ) : Prop := ∀ (G Pk D N : Type) (R : G → Type) (E : Env G R) (pub : Pk → Pub) (T : Merkle.Tree Pk Y D N) B,
  Core.Whole E → T.Apart → Counted all Sum.isRight 1 q d h B → let W := Core.beside E Ψ.E₀
  Agreement.Run.forks L pub T Ψ.Γ W B ≤ ε + doubles L.opens W (Run.namer pub B) + W.Pr ((·.isSome) <$> Run.collider T B)
/-- Theorem 2 for `N` generations and `n` proofs, with the error `ε` for hiding. `mode j D` is the advantage of `D` against generation `j`. -/
def PrivateAt (E : Env G R) (νX : X → PMF U) (keep : Bool) (mode : ℕ → Prober _ (Hashes R X U Ψ.V) X Y Key Pub Prop → ℝ)
    (N : ℕ) [NeZero N] (q d h n : ℕ) (ε : ℝ) : Prop := ∀ cut (A : Attacker R X U Y Key Pub Ψ.V Ψ.P N),
  let W := world E νX Ψ.E₀; let F b := stored keep (run cut b A)
  (∀ l, ∀ s ∈ cut l, s ⊆ l) → Queries Sum.isRight q d h A → (∀ b, Law.Calls onProve (run cut b A) n) →
  |W.Pr (L.real Ψ.Γ (Prod.fst <$> F false)) - W.Pr (L.real Ψ.Γ (Prod.fst <$> F true))| ≤ ε + 2 * ∑ j : Fin N, lonely L W j +
    ∑ b, ∑ two, ∑ t : Fin N, |mode t (teller L Ψ.T two t ((fun r => r.1 ∧ (two → r.2 = some t)) <$> F b))|
/-- The audit of section 2, and Theorem 2, at the suite's own errors. -/
def Suite.Audits : Prop := ∀ q d h, AnswersAt L Ψ q d h (Ψ.sound q d h) ∧ StaysAt L Ψ q d h (Ψ.sound q d h)
def Suite.Private (E : Env G R) (νX : X → PMF U) (mode : ℕ → Prober _ (Hashes R X U Ψ.V) X Y Key Pub Prop → ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (q d h n : ℕ), PrivateAt L Ψ E νX Ψ.keep mode N q d h n (2 * Ψ.hide q d h n)
end

/-- **The Ascon directory,** for both key sizes, lookups of at most `D` labels and shards of `2^ν` rows. -/
def AsconForms : Prop := ∀ (X S : Type) [Fintype S] [Nonempty S] long (c b ν D : ℕ) o e
    (φ : Form (asconSet c b) ((asconRotation _ S long).jobs (ν := ν) o D)), 256 ≤ b → 0 < c →
  let L := Alternating.labelling (S := S) (E (long := long))
  let Ψ := φ.suite e (25 * ν + 608)
  Ψ.Audits L ∧ Ψ.Private (X := X) L (.random Alternating.keyLaw) (fun _ => unif F320)
    (fresh L (world (.random Alternating.keyLaw) (fun _ => unif F320) Ψ.E₀))
/-- **The AES directory.** Privacy ends at AES as a pseudorandom permutation with tests. -/
def AesForms : Prop := ∀ (X S : Type) [Fintype S] [Nonempty S] (P : Block.Padding X Block) (H : Env S fun _ => Block) (c b ν D : ℕ) o e
    (φ : Form (aesSet c b) ((aesRotate _ S P).jobs (ν := ν) o D)), 256 ≤ b → 0 < c → Core.Whole H →
  let L := Block.labelling (S := S) aesPerm P
  let Ψ := φ.suite e (41 * ν + 648)
  Ψ.Audits L ∧ Ψ.Private L H (fun x => .pure (P.pad x)) fun _ D =>
    prp (world H (fun x => .pure (P.pad x)) Ψ.E₀) (fun k => aesPerm k) (ciphered P D)
open Anchored in
/-- **Theorem 3 for the anchored directory,** for clients that see roots and paths. The primed counts are for challenges. -/
def HistoryForms : Prop := ∀ (X S C Sd A G N : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (R : G → Type) (E : Env G R)
    long (c b ν ν' D n links q d h q' d' h' : ℕ) (εs : ℝ) o o' e (H : Anchored.Hash X S F320 C Sd) (T : Merkle.Tree (Pk S F320) F320 F320 N)
    (φ : Form (asconSet c b) (anchoredJobs _ S long (ν := ν) (ν' := ν') o o' D)), 256 ≤ b → 0 < c → Core.Whole E →
  let Ψ := φ.suite e (39 * max ν ν' + 1110)
  let γ := Nets.cipher long
  let W := Core.beside (Core.beside E (.random fun _ : Closing S F320 C A => unif ((Fin 4 → F320) × Sd))) Ψ.E₀
  ∀ B, T.Apart → 0 ≤ εs → γ.Sums links εs → Counted all Sum.isRight 1 q d h B → Counted all (· matches .inl (.inr _)) 1 q' d' h' B →
  Rooted.forks (n := n) γ H T Ψ.Γ W B links ≤ Ψ.sound q d h + doubles (gives γ) W ((bound γ H ·.toFork) <$> B) +
    W.Pr ((·.isSome) <$> collider (rootedClashes γ H T) (Sum.elim (Clash H) T.Holds) B) + work q' d' (h' + n + 1) * εs
open Anchored in
/-- **Theorem 4 for the anchored directory,** with `a` registrations and updates, `u` audits, `l` lookups and `s` shards to a list. -/
def HiddenForms : Prop := ∀ (X S C Sd : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] long (N : ℕ) [NeZero N]
    (c b ν ν' D a u l s q d h first : ℕ) o o' e dig le cutA cut (hidden : X → Prop)
    (φ : Form (asconSet c b) (anchoredJobs _ S long (ν := ν) (ν' := ν') o o' D)), 256 ≤ b →
  let Ψ := φ.suite e (39 * max ν ν' + 1110)
  let γ := Nets.cipher long
  let L := Anchored.labelling γ.E
  let W := anchoredWorld Ψ.E₀
  ∀ A : Anchored.Attacker X _ S F320 _ C Ψ.P Sd Ψ.V N, let M b := Anchored.run γ dig le cutA cut first hidden b A
  let B b := stored Ψ.keep (sealed γ (M b))
  (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ r, r.length ≤ a → (cutA r).length ≤ s) →
  (∀ r, r.length ≤ a → (cut r).length ≤ s) → Orders A a u l → Asks Sum.isRight q d h A →
  |W.Pr (L.real Ψ.Γ (B false)) - W.Pr (L.real Ψ.Γ (B true))| ≤
    2 * Ψ.hide q d h (u + l + (N - 1) * (3 * s + 2)) + 2 * ∑ j : Fin N, lonely L W j +
    ∑ b, ∑ t : Fin N, |fresh L W t (teller L Ψ.T false t (B b))| +
    ∑ b, |sealing W further (fun k => γ.E k) (sealer γ Ψ.T Ψ.keep (M b))| + 2 * (a * N) ^ 2 / 2 ^ 320
end Vrf.Transparency.Post
