import ShannonKEM.GeneralForm.Transform
/-!
# The chosen-ciphertext game

The attacker receives `U` public keys, `S` challenge ciphertexts, and either the encapsulated keys or
uniform strings. It also receives the rejection secrets, and learns whether each ciphertext that it
submits is accepted. The hash function is a random oracle. The long hashes of the public key and the
ciphertext are computed from a second random function, which the attacker may query too.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
variable {lm : ℕ} {B K C O : Type} {U S : ℕ} (P : Encryption lm)

/-- The positions of the answer to a decapsulation query: one bit and a shared key. -/
abbrev DecapsAnswer : Type := Option (Fin keyBits)

/-- The second random function, with the input bits `B`. -/
abbrev LongHash (B : Type) : Type := (B → Bit) → Block

/-- A program with two more kinds of step: a query to the second random function, and a query `C` to
the decapsulation oracle `k`. -/
inductive Attacker (lm : ℕ) (B K C O : Type) : Type → Type 1
  | out {ι : Type} : (O → ι) → Attacker lm B K C O ι
  | gate {ι : Type} : (Bit → Bit → Bit) → ι → ι → Attacker lm B K C O (Option ι) → Attacker lm B K C O ι
  | load {ι : Type} (array : List ℕ) (addr : List ι) (width : ℕ) :
    Attacker lm B K C O (Fin width ⊕ ι) → Attacker lm B K C O ι
  | store {ι : Type} (array : List ℕ) (addr word : List ι) :
    Attacker lm B K C O ι → Attacker lm B K C O ι
  | hash {ι : Type} : (HashInput lm → ι) → Attacker lm B K C O (Fin 1088 ⊕ ι) → Attacker lm B K C O ι
  | long {ι : Type} : (B → ι) → Attacker lm B K C O (Fin 1088 ⊕ ι) → Attacker lm B K C O ι
  | dec {ι : Type} (k : K) : (C → ι) → Attacker lm B K C O (DecapsAnswer ⊕ ι) → Attacker lm B K C O ι

/-- The three kinds of query cost `h`, `h'` and `d`. -/
def Attacker.cost (h h' d : ℕ) : {ι : Type} → Attacker lm B K C O ι → ℕ
  | _, .out _ => 0
  | _, .gate _ _ _ M => M.cost h h' d + 1
  | _, .load _ addr width M => M.cost h h' d + (addr.length + width + 1)
  | _, .store _ addr word M => M.cost h h' d + (addr.length + word.length + 1)
  | _, .hash _ M => M.cost h h' d + h
  | _, .long _ M => M.cost h h' d + h'
  | _, .dec _ _ M => M.cost h h' d + d

/-- The attacker's output, where `D` answers its decapsulation queries. -/
def Attacker.run (H : Hash lm) (G : LongHash B) (D : K → (C → Bit) → DecapsAnswer → Bit) :
    {ι : Type} → Attacker lm B K C O ι → (ι → Bit) → Memory → O → Bit
  | _, .out σ, x, _ => x ∘ σ
  | _, .gate op i j M, x, m => M.run H G D (fun o => o.elim (op (x i) (x j)) x) m
  | _, .load r addr _ M, x, m => M.run H G D (Sum.elim (fun i => (m (r, addr.map x)).getD i 0) x) m
  | _, .store r addr word M, x, m => M.run H G D x fun p => if p = (r, addr.map x) then word.map x
    else m p
  | _, .hash σ M, x, m => M.run H G D (Sum.elim (H (x ∘ σ)) x) m
  | _, .long σ M, x, m => M.run H G D (Sum.elim (G (x ∘ σ)) x) m
  | _, .dec k σ M, x, m => M.run H G D (Sum.elim (D k (x ∘ σ)) x) m

/-- The result of Decaps, and a bit that says whether the ciphertext was accepted. -/
def Encryption.decapsOracle (dig : P.Digest) (H : Hash lm) (seed : Bytes40) (sk : P.Sk)
    (z : Bytes40) (barred : Prop) (ct : P.Ciphertext → Bit) : DecapsAnswer → Bit :=
  fun o => o.elim (if ¬ barred ∧ P.decryptAndCheck H seed sk ct none = 1 then 1 else 0)
    (P.decaps dig H seed sk z barred ct)

/-- The positions of all public keys, with their seeds, and of all ciphertexts, with the real or
random keys. -/
abbrev Encryption.View (U S : ℕ) : Type :=
  Fin U × (Fin 320 ⊕ P.Pk) ⊕ Fin S × (P.Ciphertext ⊕ Fin keyBits)

/-- The same, followed by the rejection secrets. -/
abbrev Encryption.AttackerInput (U S : ℕ) : Type := P.View U S ⊕ Fin U × Fin 320

/-- The probability that the attacker accepts. Key `u` is derived from the uniform strings `a u` and
`b u`, and `z u` is its rejection secret. Ciphertext `s` has the salt and message `w s`, and is for
the key `dest s`. Oracle `k` decapsulates under the key `who k` and bars the challenges for that
key. The map `φ` turns hash output into a secret key; the theorems take `id`. The function `yes`
says whether the attacker accepts, given its oracles and its input. -/
def Encryption.ccaGame [P.RelabelPositions] (dig : LongHash B → P.Digest) {n : ℕ}
    (φ : (Fin n → Block) → P.Sk) (dest : Fin S → Fin U) (who : K → Fin U)
    (yes : Hash lm → LongHash B → (K → (P.Ciphertext → Bit) → DecapsAnswer → Bit) →
      (P.AttackerInput U S → Bit) → ℚ) (real : Prop) : ℚ :=
  avg fun G : LongHash B =>
  avg fun a : Fin U → Bytes40 => avg fun b : Fin U → Bytes40 => avg fun z : Fin U → Bytes40 =>
    avg fun w : Fin S → SaltAndMessage lm → Bit => avg fun fresh : Fin S → SharedKey =>
    avg fun H : Hash lm =>
    let x := fun u => hashStream H 4 (n + 1) (a u) (zeroPad (b u))
    let seed := fun u => first40 (x u 0)
    let sk := fun u => φ fun j => x u j.succ
    let pk := fun u => P.publicKey (P.matrix H (seed u)) (sk u)
    let c := fun s => P.coins H (seed (dest s)) (w s)
    let ct := fun s => P.encryptWith H (seed (dest s)) (pk (dest s)) (c s) (w s)
    let turn := fun u => (dig G).relabel (seed u) (pk u)
    yes H G (fun k y => P.decapsOracle (dig G) H (seed (who k)) (sk (who k)) (z (who k))
      (∃ s, dest s = who k ∧ ct s = turn (who k) y) (turn (who k) y))
      (Sum.elim (Sum.elim (fun (u, i) => Sum.elim (seed u) (pk u) i) fun (s, i) =>
        Sum.elim (turn (dest s) (ct s))
        (if real then P.sharedKey (dig G) H (seed (dest s)) (pk (dest s)) (first40 (c s 0)) (ct s)
        else fresh s) i)
        fun p => z p.1 p.2)

/-- Circuits of total cost `e` compute the digest from the second random function, at the cost `h'`
for each query. The games take `via H G = G`. -/
def Encryption.OracleDigestCost (via : Hash lm → LongHash B → LongHash B)
    (dig : LongHash B → P.Digest) (h' e : ℕ) : Prop :=
  ∃ (M : Program B (Fin 1088) (Fin 512) (Fin 320 ⊕ P.Pk))
    (N : Program B (Fin 1088) (Fin 448) (Fin 512 ⊕ Fin 320 ⊕ P.Pk ⊕ P.Ciphertext)),
    (IsCircuit M ∧ IsCircuit N) ∧ M.cost h' + N.cost h' + 512 ≤ e ∧ ∀ H G m,
      (∀ x, M.run (via H G) x m = (dig G).pkh x) ∧ ∀ x, N.run (via H G) x m = (dig G).rest x

/-- Every attacker of cost `T` has advantage at most `bound U S T h e`. A hash query costs
`h ≥ 2^14`. A query to the second random function costs at least 2^12 more than twice its length. A
decapsulation query costs at least one encryption `c`, the digest `e`, a comparison and three hash
queries. -/
def Encryption.CcaSecure [P.RelabelPositions] {n : ℕ} (φ : (Fin n → Block) → P.Sk)
    (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (B : Type) [Fintype B] (dig : LongHash B → P.Digest) (U S : ℕ) (dest : Fin S → Fin U)
    (K : Type) (who : K → Fin U) (h h' c e d T : ℕ)
    (E : Attacker lm B K P.Ciphertext Unit (P.AttackerInput U S)),
    2 ^ 14 ≤ h → 2 * Nat.card B + 2 ^ 12 ≤ h' → P.EncryptionCost h c →
      P.OracleDigestCost (fun _ G => G) dig h' e → c + e + 2 * Nat.card P.Ct + 3 * h ≤ d →
      E.cost h h' d ≤ T →
    let yes H G D y := ind (E.run H G D y (fun _ => []) () = 1)
    |P.ccaGame dig φ dest who yes True - P.ccaGame dig φ dest who yes False| ≤ bound U S T h e

end ShannonKEM.Transform
