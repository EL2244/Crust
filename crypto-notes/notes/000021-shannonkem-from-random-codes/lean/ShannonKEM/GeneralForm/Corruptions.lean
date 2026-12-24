import ShannonKEM.GeneralForm.Games
/-!
# The game with corruptions

The attacker may also corrupt keys and learn encapsulated keys. It computes which key or ciphertext
each request concerns. Only the set of the ciphertexts that it may test is fixed in advance.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
section
variable {I O : Type} {U S : ℕ}

/-- Keys and ciphertexts have names of 128 bits. -/
abbrev Name : Type := Fin 128 → Bit

/-- The attacker may corrupt a key, have an encapsulated key revealed, or test a ciphertext. -/
inductive Request | corrupt | reveal | test

/-- The answer to a request has 80 bytes. -/
abbrev RequestAnswer : Type := Fin 320 ⊕ Fin 320

/-- The entry with the name `x`, or zeros if there is none. -/
def named (nm : I → Name) (f : I → O → Bit) (x : Name) : O → Bit :=
  if h : ∃ i, nm i = x then f h.choose else fun _ => 0

/-- A corruption returns the bytes `kept` from which the key is derived. The other two requests
return the encapsulated key `sent` and the real or random key `shown`, followed by zeros. -/
def answerRequest (nu : Fin U → Name) (ns : Fin S → Name) (kept : Fin U → RequestAnswer → Bit)
    (sent shown : Fin S → SharedKey) : Request → Name → RequestAnswer → Bit
  | .corrupt => named nu kept
  | .reveal => named ns fun s => Sum.elim (fun i => bitAt (sent s) i) fun i => bitAt (sent s) (320 + i)
  | .test => named ns fun s => Sum.elim (fun i => bitAt (shown s) i) fun i => bitAt (shown s) (320 + i)

/-- Every tested ciphertext is a possible target, its encapsulated key is never revealed, and its
recipient is never corrupted. -/
def Fair (nu : Fin U → Name) (ns : Fin S → Name) (dest : Fin S → Fin U) (can : Fin S → Prop)
    (l : List (Request × Name)) : Prop :=
  ∀ s, (.test, ns s) ∈ l → can s ∧ (.reveal, ns s) ∉ l ∧ (.corrupt, nu (dest s)) ∉ l

end

variable {lm : ℕ} {B K C O : Type} {U S : ℕ} (P : Encryption lm)

/-- The attacker's input: all seeds, public keys, rejection secrets and ciphertexts. -/
abbrev Encryption.PublicData (U S : ℕ) : Type :=
  Fin U × (Fin 320 ⊕ P.Pk ⊕ Fin 320) ⊕ Fin S × P.Ciphertext

/-- An attacker that computes the name of the key for each decapsulation query, and may make
requests. -/
inductive CorruptingAttacker (lm : ℕ) (B C : Type) : Type → Type 1
  | out {ι : Type} : ι → CorruptingAttacker lm B C ι
  | gate {ι : Type} : (Bit → Bit → Bit) → ι → ι → CorruptingAttacker lm B C (Option ι) →
    CorruptingAttacker lm B C ι
  | load {ι : Type} (array : List ℕ) (addr : List ι) (width : ℕ) :
    CorruptingAttacker lm B C (Fin width ⊕ ι) → CorruptingAttacker lm B C ι
  | store {ι : Type} (array : List ℕ) (addr word : List ι) :
    CorruptingAttacker lm B C ι → CorruptingAttacker lm B C ι
  | hash {ι : Type} : (HashInput lm → ι) → CorruptingAttacker lm B C (Fin 1088 ⊕ ι) →
    CorruptingAttacker lm B C ι
  | long {ι : Type} : (B → ι) → CorruptingAttacker lm B C (Fin 1088 ⊕ ι) → CorruptingAttacker lm B C ι
  | dec {ι : Type} : (Fin 128 → ι) → (C → ι) → CorruptingAttacker lm B C (DecapsAnswer ⊕ ι) →
    CorruptingAttacker lm B C ι
  | ask {ι : Type} (k : Request) : (Fin 128 → ι) → CorruptingAttacker lm B C (RequestAnswer ⊕ ι) →
    CorruptingAttacker lm B C ι

/-- A request costs 2^10. -/
def CorruptingAttacker.cost (h h' d : ℕ) : {ι : Type} → CorruptingAttacker lm B C ι → ℕ
  | _, .out _ => 0
  | _, .gate _ _ _ M => M.cost h h' d + 1
  | _, .load _ addr width M => M.cost h h' d + (addr.length + width + 1)
  | _, .store _ addr word M => M.cost h h' d + (addr.length + word.length + 1)
  | _, .hash _ M => M.cost h h' d + h
  | _, .long _ M => M.cost h h' d + h'
  | _, .dec _ _ M => M.cost h h' d + d
  | _, .ask _ _ M => M.cost h h' d + 2 ^ 10

/-- The output bit, and the list of the requests. -/
def CorruptingAttacker.run (H : Hash lm) (G : LongHash B)
    (D : Name → (C → Bit) → DecapsAnswer → Bit) (A : Request → Name → RequestAnswer → Bit) :
    {ι : Type} → CorruptingAttacker lm B C ι → (ι → Bit) → Memory → Bit × List (Request × Name)
  | _, .out i, x, _ => (x i, [])
  | _, .gate op i j M, x, m => M.run H G D A (fun o => o.elim (op (x i) (x j)) x) m
  | _, .load r addr _ M, x, m => M.run H G D A (Sum.elim (fun i => (m (r, addr.map x)).getD i 0) x) m
  | _, .store r addr word M, x, m => M.run H G D A x fun p => if p = (r, addr.map x) then word.map x
    else m p
  | _, .hash σ M, x, m => M.run H G D A (Sum.elim (H (x ∘ σ)) x) m
  | _, .long σ M, x, m => M.run H G D A (Sum.elim (G (x ∘ σ)) x) m
  | _, .dec τ σ M, x, m => M.run H G D A (Sum.elim (D (x ∘ τ) (x ∘ σ)) x) m
  | _, .ask k τ M, x, m => (M.run H G D A (Sum.elim (A k (x ∘ τ)) x) m).map id ((k, x ∘ τ) :: ·)

/-- The probability that the attacker accepts and that its requests are fair. The keys and
ciphertexts are those of `ccaGame`, with the names `nu` and `ns`. The possible targets are `can`. -/
def Encryption.corruptionGame [P.RelabelPositions] (dig : LongHash B → P.Digest) {n : ℕ}
    (φ : (Fin n → Block) → P.Sk) (nu : Fin U → Name) (ns : Fin S → Name) (dest : Fin S → Fin U)
    (can : Fin S → Prop)
    (E : CorruptingAttacker lm B P.Ciphertext (P.PublicData U S)) (real : Prop) : ℚ :=
  avg fun G : LongHash B =>
  avg fun a : Fin U → Bytes40 => avg fun b : Fin U → Bytes40 => avg fun z : Fin U → Bytes40 =>
    avg fun w : Fin S → SaltAndMessage lm → Bit => avg fun fresh : Fin S → SharedKey =>
    Pr fun H : Hash lm =>
    let x := fun u => hashStream H 4 (n + 1) (a u) (zeroPad (b u))
    let seed := fun u => first40 (x u 0)
    let sk := fun u => φ fun j => x u j.succ
    let pk := fun u => P.publicKey (P.matrix H (seed u)) (sk u)
    let c := fun s => P.coins H (seed (dest s)) (w s)
    let ct := fun s => P.encryptWith H (seed (dest s)) (pk (dest s)) (c s) (w s)
    let turn := fun u => (dig G).relabel (seed u) (pk u)
    let sent := fun s => P.sharedKey (dig G) H (seed (dest s)) (pk (dest s)) (first40 (c s 0)) (ct s)
    let r := E.run H G (fun v y =>
      named nu (fun u => P.decapsOracle (dig G) H (seed u) (sk u) (z u)
      (∃ s, dest s = u ∧ ct s = turn u y) (turn u y)) v)
      (answerRequest nu ns (fun u => Sum.elim (a u) (b u)) sent fun s => if real then sent s
        else fresh s)
      (Sum.elim (fun (u, i) => Sum.elim (seed u) (Sum.elim (pk u) (z u)) i) fun (s, i) =>
        turn (dest s) (ct s) i) fun _ => []
    r.1 = 1 ∧ Fair nu ns dest can r.2

/-- Every attacker of cost `T` has advantage at most `bound U S V N T h d`, if there are at most `N`
possible targets with at most `V` recipients. A hash query costs `h + 2^13`, and a decapsulation
query `d`. -/
def Encryption.CorruptionSecure [P.RelabelPositions] {n : ℕ} (φ : (Fin n → Block) → P.Sk)
    (bound : (U S V N T h d : ℕ) → ℚ) : Prop :=
  ∀ (B : Type) [Fintype B] (dig : LongHash B → P.Digest) (U S V N : ℕ) (nu : Fin U → Name)
    (ns : Fin S → Name) (dest : Fin S → Fin U) (can : Fin S → Prop) (h h' c e d T : ℕ)
    (E : CorruptingAttacker lm B P.Ciphertext (P.PublicData U S)),
    (∀ u u', nu u = nu u' → u = u') → (∀ s s', ns s = ns s' → s = s') →
      Nat.card {u // ∃ s, can s ∧ dest s = u} ≤ V → Nat.card {s // can s} ≤ N →
    2 ^ 14 ≤ h → 2 * Nat.card B + 2 ^ 12 ≤ h' → P.EncryptionCost (h + 2 ^ 13) c →
      P.OracleDigestCost (fun _ G => G) dig h' e → c + e + Nat.card P.Pk + 3 * Nat.card P.Ciphertext +
      3 * (h + 2 ^ 13) ≤ d → E.cost (h + 2 ^ 13) h' d ≤ T →
    |P.corruptionGame dig φ nu ns dest can E True - P.corruptionGame dig φ nu ns dest can E False| ≤ bound U S V N T h d

end ShannonKEM.Transform
