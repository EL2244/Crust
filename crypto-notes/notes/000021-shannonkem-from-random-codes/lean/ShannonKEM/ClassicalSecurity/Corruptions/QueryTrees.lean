import ShannonKEM.ClassicalSecurity.FinalHash.FromInnerGame
/-!
# An attacker who corrupts keys, as a tree of queries

For the probabilities only her queries matter, so we forget her gates and keep the tree of her queries.
A query for a shared key becomes two nodes: a query for the pre-key, and the final hash.

The file ends with the two claims at which the parts of the proof meet. `SimulatorExists` says that a
cheap program without secret keys can tell whether she hashes a given pre-key. `ReducesToOneKey` says
that a bound for eavesdroppers on one key then gives a bound for her.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Corruptions
open Classical Sum Cca Scheme
variable {lm : ℕ} {B C : Type} {U S : ℕ}

/-! ## Trees and their runs -/

/-- The answer to a decapsulation query before the final hash: the validity bit and the pre-key. -/
abbrev InnerAnswer : Type := Option (Fin 320) → Bit

/-- A tree of queries, for ciphertexts with the positions `C`. Each node has a subtree `k` for every
answer. -/
inductive QueryTree (lm : ℕ) (C : Type) : Type
  /-- Stop with the output `b`. -/
  | ret (b : Bit)
  /-- Hash `q`. -/
  | hash (q : HashInput lm → Bit) (k : Block → QueryTree lm C)
  /-- Ask the user with the name `x` for the pre-key of `c`. -/
  | dec (x : Name) (c : C → Bit) (k : InnerAnswer → QueryTree lm C)
  /-- Corrupt, reveal or test whatever has the name `x`. -/
  | ask (κ : Request) (x : Name) (k : (RequestAnswer → Bit) → QueryTree lm C)

/-- One query of a run, without its answer. -/
inductive QueryMade (lm : ℕ) (C : Type) : Type
  /-- A hash query. -/
  | call (q : HashInput lm → Bit)
  /-- A decapsulation query. -/
  | dec (c : C → Bit)
  /-- A request to corrupt, reveal or test. -/
  | ask (κ : Request) (x : Name)

/-- The output of a tree, and the list of its queries. Hash queries are answered by `H`, requests by
`A`, and decapsulation queries by `D`, which may look at the table of the hash queries so far. A hash
query `q` enters that table as `ρ q`. -/
def runTree (ρ : (HashInput lm → Bit) → HashInput lm → Bit) (H : Hash lm)
    (D : QueryTable lm → Name → (C → Bit) → InnerAnswer) (A : Request → Name → RequestAnswer → Bit) :
    QueryTree lm C → QueryTable lm → Bit × List (QueryMade lm C)
  | .ret b, _ => (b, [])
  | .hash q k, table => (runTree ρ H D A (k (H q)) (recordQuery table (ρ q) (H q))).map id (.call q :: ·)
  | .dec x c k, table => (runTree ρ H D A (k (D table x c)) table).map id (.dec c :: ·)
  | .ask κ x k, table => (runTree ρ H D A (k (A κ x)) table).map id (.ask κ x :: ·)

/-- The tree of an attacker, given her wires and her memory. Her decapsulation query is relabelled by
`un` and answered with a pre-key. Then the input that `pt` makes of this is hashed, and `say` puts her
answer together. -/
def queryTreeOf (G : LongHash B) (un : Name → (C → Bit) → C → Bit)
    (pt : Name → (C → Bit) → InnerAnswer → HashInput lm → Bit)
    (say : Name → InnerAnswer → Block → DecapsAnswer → Bit) :
    {ι : Type} → CorruptingAttacker lm B C ι → (ι → Bit) → Memory → QueryTree lm C
  | _, .out i, x, _ => .ret (x i)
  | _, .gate op i j M, x, m => queryTreeOf G un pt say M (fun o => o.elim (op (x i) (x j)) x) m
  | _, .load r addr _ M, x, m =>
    queryTreeOf G un pt say M (Sum.elim (fun i => (m (r, addr.map x)).getD i 0) x) m
  | _, .store r addr word M, x, m =>
    queryTreeOf G un pt say M x fun p => if p = (r, addr.map x) then word.map x else m p
  | _, .hash σ M, x, m => .hash (x ∘ σ) fun y => queryTreeOf G un pt say M (Sum.elim y x) m
  | _, .long σ M, x, m => queryTreeOf G un pt say M (Sum.elim (G (x ∘ σ)) x) m
  | _, .dec τ σ M, x, m =>
    .dec (x ∘ τ) (un (x ∘ τ) (x ∘ σ)) fun r =>
      .hash (pt (x ∘ τ) (un (x ∘ τ) (x ∘ σ)) r) fun y =>
        queryTreeOf G un pt say M (Sum.elim (say (x ∘ τ) r y) x) m
  | _, .ask k τ M, x, m => .ask k (x ∘ τ) fun y => queryTreeOf G un pt say M (Sum.elim y x) m

/-! ## The tree in the game with corruptions

As in `corruptionGame`, the users and the ciphertexts have the names `nu` and `ns`, ciphertext `s` goes to
the user `dest s`, and `z` holds the secrets for implicit rejection. -/

section
variable (P : Encryption lm) [P.RelabelPositions] (dig : P.Digest) (G : LongHash B) (H : Hash lm)
  (nu : Fin U → Name) (ns : Fin S → Name) (dest : Fin S → Fin U)
  (E : CorruptingAttacker lm B P.Ciphertext (P.PublicData U S))
  (seed : Fin U → Bytes40) (pk : Fin U → P.Pk → Bit) (z : Fin U → Bytes40)
  (ct : Fin S → P.Ciphertext → Bit)

/-- What the user `x` hashes to get the shared key of `c`, if decryption gave `r`. -/
def finalInputFor (x : Name) (c : P.Ciphertext → Bit) (r : InnerAnswer) : HashInput lm → Bit :=
  finalInput (Cca.preKeyOrSecret (r none = 1) (r ∘ some) (named nu z x)) ((c ∘ inl) ∘ inl)
    (dig (Sum.elim (named nu seed x) (Sum.elim (named nu pk x) c)))

/-- The validity bit and the shared key, or zeros if no user has the name `x`. -/
def decapsAnswerFor (x : Name) (r : InnerAnswer) (y : Block) : DecapsAnswer → Bit := fun o =>
  if ∃ u, nu u = x then o.elim (bit (r none = 1)) fun i => y ⟨i, by omega⟩ else 0

/-- Relabel, under the public key of the user `x`. -/
def relabelFor (x : Name) : (P.Ciphertext → Bit) → P.Ciphertext → Bit :=
  dig.relabel (named nu seed x) (named nu pk x)

/-- The tree of the attacker `E`, when she receives these keys and ciphertexts. -/
def attackerTree : QueryTree lm P.Ciphertext :=
  queryTreeOf G (relabelFor P dig nu seed pk) (finalInputFor P dig nu seed pk z) (decapsAnswerFor nu) E
    (Sum.elim (fun (u, i) => Sum.elim (seed u) (Sum.elim (pk u) (z u)) i)
      fun (s, i) => dig.relabel (seed (dest s)) (pk (dest s)) (ct s) i)
    fun _ => []

/-- The name `x` is a user's, and `c` is none of the ciphertexts that were sent to that user. -/
def MayDecapsulate (x : Name) (c : P.Ciphertext → Bit) : Prop :=
  (∃ u, nu u = x) ∧ ¬ ∃ s, nu (dest s) = x ∧ ct s = c

/-- Decapsulation without a secret key: look up the tag among the hash queries, encrypt and compare. -/
def decapsFromTable (lg : QueryTable lm) (x : Name) (c : P.Ciphertext → Bit) : InnerAnswer :=
  if MayDecapsulate P nu dest ct x c then
    answerFromTable (fun x => streamLabel 5 0 (named nu seed x))
      (fun x μ => P.encryptWith H (named nu seed x) (named nu pk x) (P.coins H (named nu seed x) μ) μ)
      lg x c
  else fun _ => 0

/-- With decapsulation answered from her hash queries, the attacker hashes the string `κ s` together with
the salt of ciphertext `s`, for some `s` in the set `got`.

The ciphertexts in that set are handed in as `ct0`, and `Z` stands in for their shared keys. The others
are encrypted from the salts and messages `w`. Corruptions are answered with `kept`. -/
def QueriesPreKey (kept : Fin U → RequestAnswer → Bit) (got : Fin S → Prop)
    (ct0 : Fin S → P.Ciphertext → Bit) (κ : Fin S → Bytes40) (w : Fin S → SaltAndMessage lm → Bit)
    (Z fresh : Fin S → SharedKey) (real : Prop) : Prop :=
  let ct := fun s =>
    if got s then ct0 s
    else P.encryptWith H (seed (dest s)) (pk (dest s)) (P.coins H (seed (dest s)) (w s)) (w s)
  let sent := fun s =>
    if got s then Z s
    else P.sharedKey dig H (seed (dest s)) (pk (dest s))
      (first40 (P.coins H (seed (dest s)) (w s) 0)) (ct s)
  ∃ q, .call q ∈ (runTree (addChainSum P.chainLength H) H (decapsFromTable P H nu dest seed pk ct)
      (answerRequest nu ns kept sent fun s => if real then sent s else fresh s)
      (attackerTree P dig G nu dest E seed pk z ct) fun _ _ => 0).2 ∧
    ∃ s, got s ∧ (ct0 s ∘ inl) ∘ inl = (q ∘ inr) ∘ inl ∧ κ s = ((q ∘ inl) ∘ inl) ∘ inr

end

/-! ## The two halves of the proof -/

/-- A program that makes only hash queries decides the event `QueriesPreKey`. It reads the seeds, the
public keys, `ct0` and `κ` from the wires `W`. The values of `H1` at the inputs `o i` are built into it, and
take the place of its own hash function there. It costs as much as the attacker, plus an overhead for
each ciphertext, each key and each built-in value. -/
def SimulatorExists : Prop :=
  ∀ (lm U S h h' c e d T : ℕ) (X B I C : Type) [Fintype B] [Fintype I] (P : Encryption lm)
    [P.RelabelPositions] [Fintype P.Pk] [Fintype P.Ct] (dig : LongHash B → P.Digest)
    (Λ : (X → ℚ) → ℚ) (H : X → Hash lm) (W : Wires X)
    (nu : Fin U → Name) (ns : Fin S → Name) (dest : Fin S → Fin U)
    (E : CorruptingAttacker lm B P.Ciphertext (P.PublicData U S))
    (o : I → HashInput lm → Bit) (H1 : Hash lm)
    (seed : X → Fin U → Bytes40) (pk : X → Fin U → P.Pk → Bit)
    (ct0 : X → Fin S → P.Ciphertext → Bit) (κ : X → Fin S → Bytes40) (z kept got w Z fresh real),
    lm ≤ 320 → CommutesWithMeans Λ →
    -- The names are distinct.
    (∀ u u', nu u = nu u' → u = u') → (∀ s s', ns s = ns s' → s = s') →
    -- The inputs are on the wires.
    HasM W seed → HasM W pk → HasM W ct0 → HasM W κ →
    -- The prices of her queries are high enough, and her cost is at most `T`.
    2 ^ 14 ≤ h → 2 * Nat.card B + 2 ^ 12 ≤ h' → P.EncryptionCost (h + 2 ^ 13) c →
    P.OracleDigestCost (fun _ G => G) dig h' e →
    c + e + Nat.card P.Pk + 3 * Nat.card P.Ciphertext + 3 * (h + 2 ^ 13) ≤ d →
    E.cost (h + 2 ^ 13) h' d ≤ T →
    Attains (K := Empty) (C := C) Λ H (fun _ k => k.elim) h 0
      (T + S * (d + P.chainLength * (h + 2 ^ 13)) + U * (Nat.card P.Pk + 2 ^ 11) + Nat.card I * 2306)
      W (fun _ _ => []) fun x => avg fun G =>
        ind (QueriesPreKey P (dig G) G (replaceOn (fun q => ∃ i, o i = q) H1 (H x)) nu ns dest E (seed x) (pk x)
          z kept got (ct0 x) (κ x) w Z fresh real)

/-- Suppose that no eavesdropper on one key and `S'` ciphertexts tells their pre-keys from uniform strings
with advantage above `α + β S'`. Then an attacker who corrupts keys, with `N` targets for `V` recipients,
has advantage at most `V α + N β`, plus terms for guesses, collisions and decryption failures. Both bounds
are claimed only for the sizes and costs that satisfy `ok`. -/
def ReducesToOneKey : Prop :=
  ∀ (lm n p : ℕ) (P : Encryption lm) [Fintype P.Sk] [Nonempty P.Sk] [Fintype P.Pk] [Fintype P.Ct]
    (φ : (Fin n → Block) → P.Sk) (δ : ℕ → ℚ) (q : ℚ) (α β : (U S V N T h d : ℕ) → ℚ)
    (ok : (U S V N T h d : ℕ) → Prop),
    Unif φ → CountersFit P.withLongTag → n + 1 < 2 ^ 56 → 64 ≤ lm ∧ lm ≤ 320 →
    (∀ U, P.withLongTag.WorstKeyFailure U (δ U)) →
    -- At most a fraction `q` of the hash queries complete a chain.
    (1 : ℚ) / P.chainLength + P.chainLength / 2 ^ 207 ≤ q ∧ q ≤ 2 →
    -- The bound for eavesdroppers, at the cost of the simulator.
    (∀ U S V N T h d, 2 ^ 14 ≤ h → ok U S V N T h d → 0 ≤ α U S V N T h d ∧ 0 ≤ β U S V N T h d ∧
      ∀ S', 0 < U → S' ≤ N → S' ≤ S →
        ∀ M : InnerAttacker lm Empty P.withLongTag.Ciphertext (P.withLongTag.InnerInput 1 S'),
          M.cost h 0 ≤ T + S * (d + P.chainLength * (h + 2 ^ 13)) +
            U * (Nat.card P.Pk + 2 ^ 11 + (P.matrixBlocks + (n + 1)) * 2306) + 4 →
          P.withLongTag.innerGameProb φ (fun _ => 0) Empty.elim M True -
              P.withLongTag.innerGameProb φ (fun _ => 0) Empty.elim M False ≤
            α U S V N T h d + β U S V N T h d * S') →
    (pad P p).withLongTag.CorruptionSecure φ fun U S V N T h d =>
      if ok U S V N T h d then
        V * (α U S V N T h d + T / h * (1 + N * (N * N) / 2 ^ 256) / 2 ^ 320) + N * β U S V N T h d +
          T / h * (q * (257 / 256 * δ U + U / 2 ^ 312 + 2 ^ lm / 2 ^ 559)) +
          (3 * (U * U) + 3 * (S * S)) / 2 ^ 320 + T * U / 2 ^ 448
      else 1

end ShannonKEM.Transform.Corruptions
