import Vrf.Transparency.Cipher.Statement.Forms
import Vrf.Transparency.Cipher.Statement.Totals
/-! # The headline claims at the page's numbers

Twelve generations, lookups of three labels, shards of `2^18` rows, `2^20` counters or more and `2^40` proofs or fewer. `W` bounds the
attacker's work with `2^65` honest calls. The errors are those of `Totals` and `SoundFigures`. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Core Vrf.Qrom Vrf.Math Transparency.Lists Nets Agreement

section
variable {F : Whole} {Key Pub U Y S I : Type} {C : Keys F.G.K Key Pub U Y} {rel : S → Key × Key → Prop} {J : I → Job C rel}
def Form.chained : Form F J → Bool | .digests => true | _ => false
def Form.ciphered : Form F J → Bool | .trees .. | .numbered .. => true | _ => false
def Form.stores : Form F J → Bool | .trees .. => true | _ => false
end
/-- Soundness for one shape with `r` rounds. -/
def shapeSound (chained : Bool) (r : ℕ) (W : ℝ) : ℝ :=
  if chained then W / 2 ^ 129 + Select.chainBound W (3 / 2 ^ 128) (2 ^ 256) (r + 4) else 3 * W / 2 ^ 128

def AsconPage : Prop := ∀ (X S : Type) [Fintype S] [Nonempty S] long (c b q d h : ℕ) (W : ℝ) o e
    (φ : Form (asconSet c b) ((asconRotation _ S long).jobs (ν := 18) o 3)), 2 ^ 20 ≤ c → 256 ≤ b → work q d (h + 2 ^ 65) ≤ W →
  let L := Alternating.labelling (S := S) (E (long := long)); let Ψ := φ.suite e 1058
  AnswersAt L Ψ q d h (5 * shapeSound φ.chained 1058 W) ∧ StaysAt L Ψ q d h (5 * shapeSound φ.chained 1058 W) ∧
  PrivateAt (X := X) L Ψ (.random Alternating.keyLaw) (fun _ => unif F320) φ.stores
    (fresh L (world (.random Alternating.keyLaw) (fun _ => unif F320) Ψ.E₀)) 12 q d h (2 ^ 40) (2 * (5 * shapeErr φ.ciphered W))
def AesPage : Prop := ∀ (X S : Type) [Fintype S] [Nonempty S] (P : Block.Padding X Block) (H : Env S fun _ => Block) (c b q d h : ℕ) (W : ℝ)
    o e (φ : Form (aesSet c b) ((aesRotate _ S P).jobs (ν := 18) o 3)), 2 ^ 20 ≤ c → 256 ≤ b → Core.Whole H → work q d (h + 2 ^ 65) ≤ W →
  let L := Block.labelling (S := S) aesPerm P; let Ψ := φ.suite e 1386
  AnswersAt L Ψ q d h (5 * shapeSound φ.chained 1386 W) ∧ StaysAt L Ψ q d h (5 * shapeSound φ.chained 1386 W) ∧
  PrivateAt L Ψ H (fun x => .pure (P.pad x)) φ.stores
    (fun _ D => prp (world H (fun x => .pure (P.pad x)) Ψ.E₀) (fun k => aesPerm k) (Post.ciphered P D)) 12 q d h (2 ^ 40)
    (2 * (5 * shapeErr φ.ciphered W))
open Anchored in
def HistoryPage : Prop := ∀ (X S C Sd A G N : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (R : G → Type) (E : Env G R)
    long (c b n q d h q' d' h' : ℕ) (W : ℝ) o o' e (H : Anchored.Hash X S F320 C Sd) (T : Merkle.Tree (Pk S F320) F320 F320 N)
    (φ : Form (asconSet c b) (anchoredJobs _ S long (ν := 18) (ν' := 16) o o' 3)), 2 ^ 20 ≤ c → 256 ≤ b → Core.Whole E →
  work q d (h + 2 ^ 65) ≤ W → work q' d' (h' + n + 1) ≤ W →
  let Ψ := φ.suite e 1812; let γ := Nets.cipher long
  let V := Core.beside (Core.beside E (.random fun _ : Closing S F320 C A => unif ((Fin 4 → F320) × Sd))) Ψ.E₀
  ∀ B, T.Apart → γ.Sums (2 ^ 40) (1 / 2 ^ 128) → Counted all Sum.isRight 1 q d h B → Counted all (· matches .inl (.inr _)) 1 q' d' h' B →
  Rooted.forks (n := n) γ H T Ψ.Γ V B (2 ^ 40) ≤ 6 * shapeSound φ.chained 1812 W + W / 2 ^ 128 +
    doubles (gives γ) V ((bound γ H ·.toFork) <$> B) + V.Pr ((·.isSome) <$> collider (rootedClashes γ H T) (Sum.elim (Clash H) T.Holds) B)
open Anchored in
def HiddenPage : Prop := ∀ (X S C Sd : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] long
    (c b a u l s q d h first : ℕ) (W : ℝ) o o' e dig le cutA cut (hidden : X → Prop)
    (φ : Form (asconSet c b) (anchoredJobs _ S long (ν := 18) (ν' := 16) o o' 3)), 2 ^ 20 ≤ c → 256 ≤ b → work q d (h + 2 ^ 65) ≤ W →
  12 * a ≤ 2 ^ 40 → u + l + 11 * (3 * s + 2) ≤ 2 ^ 40 →
  let Ψ := φ.suite e 1812; let γ := Nets.cipher long; let L := Anchored.labelling γ.E; let V := anchoredWorld Ψ.E₀
  ∀ A : Anchored.Attacker X _ S F320 _ C Ψ.P Sd Ψ.V 12, let M b := Anchored.run γ dig le cutA cut first hidden b A
  let B b := stored φ.stores (sealed γ (M b))
  (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ r, r.length ≤ a → (cutA r).length ≤ s) →
  (∀ r, r.length ≤ a → (cut r).length ≤ s) → Orders A a u l → Asks Sum.isRight q d h A →
  |V.Pr (L.real Ψ.Γ (B false)) - V.Pr (L.real Ψ.Γ (B true))| ≤ 2 * (6 * shapeErr φ.ciphered W) + 2 * ∑ j : Fin 12, lonely L V j +
    ∑ b, ∑ t : Fin 12, |fresh L V t (teller L Ψ.T false t (B b))| +
    ∑ b, |sealing V further (fun k => γ.E k) (sealer γ Ψ.T φ.stores (M b))| + 2 * (2 ^ 40) ^ 2 / 2 ^ 320
end Vrf.Transparency.Post
