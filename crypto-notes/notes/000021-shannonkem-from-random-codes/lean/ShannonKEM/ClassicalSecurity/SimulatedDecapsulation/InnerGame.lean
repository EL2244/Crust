import ShannonKEM.GeneralForm.Games
/-!
# The inner game

The *inner game* is the chosen-ciphertext game for the pre-key, before the final hash. A decryption query
is answered with a bit 1 and the pre-key if the ciphertext is valid, and with zeros otherwise.
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
variable {lm : ℕ}
variable (P : Encryption lm) (H : Hash lm) {K C : Type} {U S : ℕ}

/-- A program with one more step: send the bits `C` to the decryption oracle `k`. -/
inductive InnerAttacker (lm : ℕ) (K C : Type) : Type → Type 1
  | out {ι : Type} : ι → InnerAttacker lm K C ι
  | gate {ι : Type} : (Bit → Bit → Bit) → ι → ι → InnerAttacker lm K C (Option ι) →
    InnerAttacker lm K C ι
  | load {ι : Type} (array : List ℕ) (addr : List ι) (width : ℕ) :
    InnerAttacker lm K C (Fin width ⊕ ι) → InnerAttacker lm K C ι
  | store {ι : Type} (array : List ℕ) (addr word : List ι) :
    InnerAttacker lm K C ι → InnerAttacker lm K C ι
  | hash {ι : Type} : (HashInput lm → ι) → InnerAttacker lm K C (Fin 1088 ⊕ ι) → InnerAttacker lm K C ι
  | dec {ι : Type} (k : K) : (C → ι) → InnerAttacker lm K C (Option (Fin 320) ⊕ ι) →
    InnerAttacker lm K C ι

/-- A hash query costs `h`, and a decryption query `d`. -/
def InnerAttacker.cost (h d : ℕ) : {ι : Type} → InnerAttacker lm K C ι → ℕ
  | _, .out _ => 0
  | _, .gate _ _ _ M => M.cost h d + 1
  | _, .load _ addr width M => M.cost h d + (addr.length + width + 1)
  | _, .store _ addr word M => M.cost h d + (addr.length + word.length + 1)
  | _, .hash _ M => M.cost h d + h
  | _, .dec _ _ M => M.cost h d + d

/-- The output bit. -/
def InnerAttacker.run (D : K → (C → Bit) → Option (Fin 320) → Bit) :
    {ι : Type} → InnerAttacker lm K C ι → (ι → Bit) → Memory → Bit
  | _, .out i, x, _ => x i
  | _, .gate op i j M, x, m => M.run D (fun o => o.elim (op (x i) (x j)) x) m
  | _, .load r addr _ M, x, m => M.run D (Sum.elim (fun i => (m (r, addr.map x)).getD i 0) x) m
  | _, .store r addr word M, x, m => M.run D x fun p => if p = (r, addr.map x) then word.map x else m p
  | _, .hash σ M, x, m => M.run D (Sum.elim (H (x ∘ σ)) x) m
  | _, .dec k σ M, x, m => M.run D (Sum.elim (D k (x ∘ σ)) x) m

/-- The attacker sees `U` public keys, `S` ciphertexts, and either their pre-keys or uniform
strings. -/
abbrev Encryption.InnerInput (U S : ℕ) : Type := Fin U × (Fin 320 ⊕ P.Pk) ⊕ Fin S × (P.Ciphertext ⊕ Fin 320)

/-- The attacker accepts. Ciphertext `s` is for the key `dest s`. Oracle `k` decrypts, under the key
`who k`, anything but the ciphertexts for that key. -/
def Encryption.InnerAccepts (dest : Fin S → Fin U) (who : K → Fin U)
    (E : InnerAttacker lm K P.Ciphertext (P.InnerInput U S)) (real : Prop) (seed : Fin U → Bytes40)
    (sk : Fin U → P.Sk) (m : Fin S → SaltAndMessage lm → Bit) (fresh : Fin S → Bytes40) : Prop :=
  let pk := fun u => P.publicKey (P.matrix H (seed u)) (sk u)
  let z := fun s => P.coins H (seed (dest s)) (m s)
  let ct := fun s => P.encryptWith H (seed (dest s)) (pk (dest s)) (z s) (m s)
  E.run H (fun k c => if ∃ s, dest s = who k ∧ ct s = c then fun _ => 0
    else P.decryptAndCheck H (seed (who k)) (sk (who k)) c)
    (Sum.elim (fun (u, i) => Sum.elim (seed u) (pk u) i) fun (s, i) =>
      Sum.elim (ct s) (if real then first40 (z s 0) else fresh s) i) (fun _ => []) = 1

/-- The probability that the attacker accepts. Each key is derived from 80 uniform bytes. -/
def Encryption.innerGameProb {n : ℕ} (φ : (Fin n → Block) → P.Sk) (dest : Fin S → Fin U) (who : K → Fin U)
    (E : InnerAttacker lm K P.Ciphertext (P.InnerInput U S)) (real : Prop) : ℚ :=
  avg fun a : Fin U → Bytes40 => avg fun b : Fin U → Bytes40 => avg fun m => avg fun fresh =>
    Pr fun H : Hash lm =>
    let x := fun u => hashStream H 4 (n + 1) (a u) (zeroPad (b u))
    P.InnerAccepts H dest who E real (fun u => first40 (x u 0)) (fun u => φ fun j => x u j.succ) m fresh

/-- The cost `d` of a decryption query covers an encryption and a comparison. -/
def Encryption.Charged (h d : ℕ) : Prop :=
  ∃ M : Program (HashInput lm) (Fin 1088) P.Ciphertext (Fin 320 ⊕ P.Pk ⊕ SaltAndMessage lm),
    M.cost h + 2 * Nat.card P.Ct + h ≤ d ∧
  ∀ H seed pk m, M.run H (Sum.elim seed (Sum.elim pk m)) (fun _ => []) =
    P.encryptWith H seed pk (P.coins H seed m) m

/-- Every attacker of cost `T` has advantage at most `bound U S T h` in the inner game. -/
def Encryption.InnerSecure {n : ℕ} (φ : (Fin n → Block) → P.Sk)
    (bound : ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (U S : ℕ) (dest : Fin S → Fin U) (K : Type) (who : K → Fin U) (h d T : ℕ)
    (E : InnerAttacker lm K P.Ciphertext (P.InnerInput U S)),
    2 ^ 14 ≤ h → (K → P.Charged h d) → E.cost h d ≤ T →
    |P.innerGameProb φ dest who E True - P.innerGameProb φ dest who E False| ≤ bound U S T h

end ShannonKEM.Transform
