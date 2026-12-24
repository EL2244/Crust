import ShannonKEM.ClassicalSecurity.Corruptions.TableSteps
/-!
# Running an attacker who corrupts, from tables

The attacker computes which user or ciphertext each of her queries concerns. So the simulator finds what
it needs in tables, at the address that she names: the public keys, the challenges that it must refuse,
and the answers to her requests. It answers a decapsulation query from the log of her hash queries, and
draws the long hash lazily.

Once the tables are written, it costs no more than she does to find out whether she makes a watched hash
query (`run_from_tables`).
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Simulator
open Classical Sum Cca Corruptions
set_option maxRecDepth 20000
variable {X K C J B : Type} {lm h h' d d' c e U S : ℕ} {μ : (X → ℚ) → ℚ} {H : X → Hash lm}
  {D : X → K → (C → Bit) → Option (Fin 320) → Bit} {P : Encryption lm} {W : Wires X} {m m' : X → Memory}

/-! ## The event that the simulator detects -/

/-- The salt and pre-key of some hash query in the list are watched. -/
def HasWatched (watched : (Fin 256 ⊕ Fin 320 → Bit) → Prop) (queries : List (QueryMade lm C)) : Prop :=
  ∃ q, .call q ∈ queries ∧ watched (saltAndPreKey q)

section
variable {watched : (Fin 256 ⊕ Fin 320 → Bit) → Prop} {l : List (QueryMade lm C)}
omit [KeyLength]

theorem hasWatched_hash {q} :
    HasWatched watched (.call q :: l) ↔ watched (saltAndPreKey q) ∨ HasWatched watched l := by
  simp [HasWatched, or_and_right, _root_.exists_or]

theorem hasWatched_decaps {ct} : HasWatched watched (.dec ct :: l) ↔ HasWatched watched l := by
  simp [HasWatched]

theorem hasWatched_request {k x} : HasWatched watched (.ask k x :: l) ↔ HasWatched watched l := by
  simp [HasWatched]

end

/-- What the simulator knows about the `U` users and the `S` ciphertexts. -/
structure Knowledge (P : Encryption lm) (U S : ℕ) where
  userName : Fin U → Name
  recipient : Fin S → Fin U
  seed : Fin U → Bytes40
  pk : Fin U → P.Pk → Bit
  /-- The secrets for implicit rejection. -/
  ζ : Fin U → Bytes40
  ct : Fin S → P.Ciphertext → Bit
  /-- The answers to the requests to corrupt, reveal and test. -/
  answers : Request → Name → RequestAnswer → Bit
  /-- The salts and pre-keys for which it watches. -/
  watched : (Fin 256 ⊕ Fin 320 → Bit) → Prop

namespace Knowledge
variable (know : Knowledge P U S)

/-- The entry for a name: whether a user has it, and that user's seed, public key and secret ζ. -/
def userEntry (name : Name) : Option (Fin 320 ⊕ P.Pk ⊕ Fin 320) → Bit := fun o =>
  o.elim (bit (∃ u, know.userName u = name)) (Sum.elim (named know.userName know.seed name)
    (Sum.elim (named know.userName know.pk name) (named know.userName know.ζ name)))

/-- The entry for a name and a ciphertext: whether it is a challenge for that user. -/
def challengeEntry (q : Fin 128 ⊕ P.Ciphertext → Bit) (_ : Unit) : Bit :=
  bit (∃ s, know.userName (know.recipient s) = q ∘ inl ∧ know.ct s = q ∘ inr)

/-- The validity bit and the pre-key for a ciphertext, found from the log. -/
def decrypt (H : Hash lm) : QueryTable lm → Name → (P.Ciphertext → Bit) → Option (Fin 320) → Bit :=
  decapsFromTable P H know.userName know.recipient know.seed know.pk know.ct

/-- The input of the final hash, from that result, the core ciphertext and its digest. -/
def finalQuery (name : Name) (result : Option (Fin 320) → Bit) (y : P.Ciphertext ⊕ Fin 448 → Bit) :
    HashInput lm → Bit :=
  finalInput (Cca.preKeyOrSecret (result none = 1) (result ∘ some) (named know.userName know.ζ name))
    (((y ∘ inl) ∘ inl) ∘ inl) (y ∘ inr)

/-- The rest `E` of the attacker makes a watched hash query, if the hash functions are `H` and `G`. -/
def Catches [P.RelabelPositions] (dig : LongHash B → P.Digest) (H : Hash lm) (G : LongHash B)
    (E : CorruptingAttacker lm B P.Ciphertext J) (s : J → Bit) (own : Memory) (log : QueryTable lm) : Prop :=
  HasWatched know.watched (runTree (addChainSum P.chainLength H) H (know.decrypt H) know.answers
    (queryTreeOf G (relabelFor P (dig G) know.userName know.seed know.pk)
      (finalInputFor P (dig G) know.userName know.seed know.pk know.ζ) (decapsAnswerFor know.userName) E s own) log).2

end Knowledge

/-! ## The memories -/

variable [Fintype B] [Fintype P.Pk] [Fintype P.Ct] {p : (HashInput lm → Bit) → Prop} {H₁ : Hash lm}
  {know : X → Knowledge P U S}

/-- The memory with the answers to each kind of request. -/
def answerMemory : Request → ℕ | .corrupt => 6 | .reveal => 7 | .test => 8

/-- The tables that stay the same during the run. -/
structure HoldsTables (m : X → Memory) (p : (HashInput lm → Bit) → Prop) (H₁ : Hash lm)
    (know : X → Knowledge P U S) : Prop where
  fixed : HoldsTable [2] m fun _ => fixedValues p H₁
  watched : HoldsTable [3] m fun x q (_ : Unit) => bit ((know x).watched q)
  users : HoldsTable [4] m fun x => (know x).userEntry
  challenges : HoldsTable [5] m fun x => (know x).challengeEntry
  answers : ∀ k, HoldsTable [answerMemory k] m fun x => (know x).answers k

omit [KeyLength] in
theorem HoldsTables.of_same (tables : HoldsTables m p H₁ know)
    (same : ∀ i x u, m' x ([i + 2], u) = m x ([i + 2], u)) : HoldsTables m' p H₁ know where
  fixed := tables.fixed.of_unchanged (same 0)
  watched := tables.watched.of_unchanged (same 1)
  users := tables.users.of_unchanged (same 2)
  challenges := tables.challenges.of_unchanged (same 3)
  answers k := (tables.answers k).of_unchanged (by cases k; exacts [same 4, same 5, same 6])

/-- All memories of the simulator. -/
structure HoldsRun (m : X → Memory) (p : (HashInput lm → Bit) → Prop) (H₁ : Hash lm) (H : X → Hash lm)
    (know : X → Knowledge P U S) (own : X → Memory) (long : X → LongHashTable B) (log : X → QueryTable lm) : Prop where
  tables : HoldsTables m p H₁ know
  /-- The attacker has her own memories. -/
  attacker : ∀ x name u, m x (0 :: name, u) = own x (name, u)
  /-- The values of the long hash that have been drawn. -/
  holds_long : HoldsTable [] m long
  holds_log : HoldsLog P.chainLength (fun x => replaceOn p H₁ (H x)) m log

variable {own : X → Memory} {long : X → LongHashTable B} {log : X → QueryTable lm}

namespace HoldsRun
omit [KeyLength]

theorem change_long {long' : X → LongHashTable B} (before : HoldsRun m p H₁ H know own long log)
    (stored : HoldsTable [] m' long') (same : OnlyChanges [] m m') : HoldsRun m' p H₁ H know own long' log where
  tables := before.tables.of_same fun _ x _ => same x _ (by simp)
  attacker x name u := (same x _ (by simp)).trans (before.attacker x name u)
  holds_long := stored
  holds_log := before.holds_log.of_same fun x _ => same x _ (by simp)

theorem change_log {log'} (before : HoldsRun m p H₁ H know own long log)
    (stored : HoldsLog P.chainLength (fun x => replaceOn p H₁ (H x)) m' log') (same : OnlyChanges [1] m m') :
    HoldsRun m' p H₁ H know own long log' where
  tables := before.tables.of_same fun _ x _ => same x _ (by simp)
  attacker x name u := (same x _ (by simp)).trans (before.attacker x name u)
  holds_long := before.holds_long.of_unchanged fun x _ => same x _ (by simp)
  holds_log := stored

theorem change_own (before : HoldsRun m p H₁ H know own long log) (name : List ℕ)
    (address word : X → List Bit) :
    HoldsRun (fun x a => if a = (0 :: name, address x) then word x else m x a) p H₁ H know
      (fun x a => if a = (name, address x) then word x else own x a) long log where
  tables := before.tables.of_same fun _ _ _ => ite_eq_right (by simp)
  attacker x name u := by simp [before.attacker]
  holds_long := before.holds_long.of_unchanged fun _ _ => ite_eq_right (by simp)
  holds_log := before.holds_log.of_same fun _ _ => ite_eq_right (by simp)

end HoldsRun

/-! ## A decapsulation query -/

section
variable {name : X → Name} (user : HasV W fun x => (know x).userEntry (name x))
include user

/-- Decrypt from the log, for the cost `c` of an encryption and three gates for each bit of the
ciphertext. -/
theorem decrypt_from_log (short : lm ≤ 320) (encryption : P.EncryptionCost (h + 2 ^ 13) c)
    (tables : HoldsTables m p H₁ know) (hlog : HoldsLog P.chainLength (fun x => replaceOn p H₁ (H x)) m log)
    (hname : HasV W name) {ct : X → P.Ciphertext → Bit} (hct : HasV W ct) :
    CanCompute μ H D h d' (c + 3 * Nat.card P.Ciphertext + 3600) W m fun x =>
      (know x).decrypt (replaceOn p H₁ (H x)) (log x) (name x) (ct x) := by
  obtain ⟨entries, stored, rfl⟩ := hlog
  let seed (x) := named (know x).userName (know x).seed (name x)
  let pk (x) := named (know x).userName (know x).pk (name x)
  let entry (x) := entries x (Sum.elim (streamLabel 5 0 (seed x)) (ct x ∘ inl))
  have hseed : HasV W seed := fun i => user (some (inl i))
  have hpk : HasV W pk := fun i => user (some (inr (inl i)))
  have address : HasV W fun x => Sum.elim (streamLabel 5 0 (seed x)) (ct x ∘ inl) :=
    hasV_append (hasV_append (hasV_append (fun _ => .const _) hseed) fun _ => .const _) fun _ => hct _
  intro rest v next
  refine Attains.mono (c := rest + Nat.card (Option (Fin 320)) * 1 + 1 + (2 * Nat.card P.Ciphertext + 323) + c +
    1 + 2818 + (Nat.card (Fin 128 ⊕ P.Ciphertext) + Nat.card Unit + 1)) ?_ (by count_bits)
  -- Look up whether the ciphertext is a challenge, and its entry in the log.
  refine Attains.get tables.challenges (hasV_append hname hct) fun V₁ later₁ isChallenge => ?_
  refine (Attains.get stored (hasV_later address later₁) fun V₂ later₂ found => ?_).mono
    (Nat.add_le_add_left (log_access short) _)
  -- Encrypt the message of that entry.
  refine Attains.gates (n := 1) (C1.un (n := 0) (· + 1) (later₂ (later₁ (hct (inl (inr 0))))).c1)
    fun V₃ later₃ wrong => ?_
  have later : Later W V₃ := fun g => later₃ (later₂ (later₁ g))
  refine (canHash_spoiled short tables.fixed (claim := fun x => entry x ∘ inr) (fun _ => later₃ (found _))
    (wrong _ rfl)).encrypt encryption (w := fun x => entryMessage (entry x ∘ inl)) (hasV_later hseed later)
    (hasV_later hpk later) (fun _ => later₃ (found _)) _ _ fun V₄ later₄ again => ?_
  -- Compare.
  refine Attains.gates (reply_cost (entry := fun x => entry x ∘ inl) (fun _ => later₄ (later₃ (found _))) again
    (hasV_later hct fun g => later₄ (later g))) fun V₅ later₅ replied => ?_
  -- Refuse an unknown name and a challenge.
  have allowed : B1 1 V₅ fun x =>
      MayDecapsulate P (know x).userName (know x).recipient (know x).ct (name x) (ct x) :=
    B1.op (fun isUser refused => isUser ∧ ¬ refused) (p := fun x => ∃ u, (know x).userName u = name x)
      ((later₅ (later₄ (later (user none)))).c1 (n := 0))
      ((later₅ (later₄ (later₃ (later₂ (isChallenge ()))))).c1 (n := 0))
  refine Attains.gates allowed fun V₆ later₆ isAllowed => ?_
  refine Attains.gates (masked_cost (isAllowed _ rfl) (hasV_later (hasV replied) later₆) ?_ ?_)
    fun V later₇ result =>
      next V (fun g => later₇ (later₆ (later₅ (later₄ (later g))))) (hasV result)
  · exact fun x yes => (ite_eq_left yes).trans (replyFromEntry_readStored P (entries x) _ _ (ct x))
  · exact fun x no => ite_eq_right no

omit [Fintype P.Pk] [Fintype P.Ct] in
/-- Choose between the pre-key and ζ, and put the input of the final hash together. -/
theorem finalQuery_cost {result : X → Option (Fin 320) → Bit} {y : X → P.Ciphertext ⊕ Fin 448 → Bit}
    (hresult : HasV W result) (hy : HasV W y) :
    Cost 960 W (vec fun x => (know x).finalQuery (name x) (result x) (y x)) := by
  have choose : Cost (Nat.card (Fin 320) * (0 + 0 + 3)) W (vec fun x =>
      Cca.preKeyOrSecret (result x none = 1) (result x ∘ some) (named (know x).userName (know x).ζ (name x))) := by
    refine Cost.vec fun i => C1.congr (C1.mux (· = 1) (hresult none) ((hresult (some i)).c1 (n := 0))
      ((user (some (inr (inr i)))).c1 (n := 0))) fun x => ?_
    unfold Cca.preKeyOrSecret
    by_cases valid : result x none = 1
    · rw [ite_eq_left valid, ite_eq_left valid]; rfl
    · rw [ite_eq_right valid, ite_eq_right valid]; rfl
  refine (choose.bind (m := 0) fun V later chosen => .done (HasV.vec ?_)).le (by count_bits)
  exact has_last (hasV chosen) (fun _ => later (hy _)) fun _ => later (hy _)

omit [Fintype P.Pk] [Fintype P.Ct] in
/-- The answer consists of the validity bit and the shared key, or of zeros for an unknown name. -/
theorem answer_cost {result : X → Option (Fin 320) → Bit} {block : X → Block} (hresult : HasV W result)
    (hblock : HasV W block) :
    Cost 386 W (vec fun x => decapsAnswerFor (know x).userName (name x) (result x) (block x)) := by
  have valid : B1 1 W fun x => result x none = 1 :=
    C1.un (n := 0) (fun u => bit (u = 1)) (hresult none).c1
  refine (Cost.bind valid fun V later isValid =>
    masked_cost (p := fun x => ∃ u, (know x).userName u = name x) (later (user none))
      (hasV_prepend (b := fun x (i : Fin keyBits) => block x ⟨i, by omega⟩) (isValid _ rfl)
        fun _ => later (hblock _)) ?_ ?_).le (by count_bits)
  · exact fun x yes => funext fun _ => ite_eq_left yes
  · exact fun x no => funext fun _ => ite_eq_right no

end

/-! ## The whole run -/

/-- **Once the tables are written, the simulator costs no more than the attacker.** It accepts if she has
been `caught` already or makes a watched query from here on. Her price `d` for a decapsulation covers an
encryption `c`, the digest `e`, the look-ups and the final hash. -/
theorem run_from_tables [P.RelabelPositions] {dig : LongHash B → P.Digest} (linear : CommutesWithMeans μ)
    (short : lm ≤ 320) (longPrice : 2 * Nat.card B + 2 ^ 12 ≤ h')
    (encryption : P.EncryptionCost (h + 2 ^ 13) c) (digest : P.OracleDigestCost (fun _ G => G) dig h' e)
    (price : c + e + Nat.card P.Pk + 3 * Nat.card P.Ciphertext + 3 * (h + 2 ^ 13) ≤ d)
    (E : CorruptingAttacker lm B P.Ciphertext J) {s : X → J → Bit} {caught : X → Prop} (wires : HasV W s)
    (flag : Has W fun x => bit (caught x)) (memories : HoldsRun m p H₁ H know own long log) :
    Attains μ H D h d' (E.cost (h + 2 ^ 13) h' d) W m fun x => avg fun G => ind (caught x ∨
      (know x).Catches dig (replaceOn p H₁ (H x)) (withDrawnValues (long x) G) E (s x) (own x) (log x)) := by
  induction E generalizing W m own long log caught with
  | out σ =>
    refine (Attains.out flag).congr fun x => (avg_congr fun G => ind_congr ?_).trans (avg_const _)
    simp [Knowledge.Catches, queryTreeOf, runTree, HasWatched, bit_one]
  | gate op a b E ih =>
    refine Attains.gates ((wires a).op op (wires b)) fun V later result => ?_
    exact ih (hasV_prepend (result _ rfl) (hasV_later wires later)) (later flag) memories
  | load name address width E ih =>
    refine Attains.load (0 :: name) address width wires ?_
    simp only [memories.attacker]
    exact ih (s := fun x => Sum.elim (fun i => (own x (name, address.map (s x))).getD i 0) (s x))
      (hasV_append (fun i => .inl (.inr ⟨i, rfl⟩)) fun i => (wires i).imp_left .inl)
      (flag.imp_left .inl) memories
  | store name address word E ih =>
    exact Attains.store (0 :: name) address word wires wires (ih wires flag
      (memories.change_own name (fun x => address.map (s x)) fun x => word.map (s x)))
  | hash σ E ih =>
    refine handle_hash_query short memories.tables.fixed memories.tables.watched memories.holds_log flag
      (q := fun x => s x ∘ σ) (fun _ => wires _) fun V m' later answer flag' logged same => ?_
    exact (ih (hasV_append answer (hasV_later wires later)) flag' (memories.change_log logged same)).congr
      fun x => avg_congr fun G => ind_congr ((or_congr_right hasWatched_hash).trans _root_.or_assoc.symm)
  | long σ E ih =>
    refine Supplies.longHash linear longPrice (q := fun x => s x ∘ σ) (fun _ => wires _) m long
      (fun x G y => ind (caught x ∨
        (know x).Catches dig (replaceOn p H₁ (H x)) G E (Sum.elim y (s x)) (own x) (log x))) _
      memories.holds_long fun V m' long' y later answer stored same => ?_
    exact ih (hasV_append answer (hasV_later wires later)) (later flag) (memories.change_long stored same)
  | ask k τ E ih =>
    refine (Attains.get (c := E.cost (h + 2 ^ 13) h' d) (memories.tables.answers k) (u := fun x => s x ∘ τ)
      (fun _ => wires _) fun V later answer => ?_).mono (by rw [CorruptingAttacker.cost]; count_bits)
    exact (ih (hasV_append answer (hasV_later wires later)) (later flag) memories).congr
      fun x => avg_congr fun G => ind_congr (or_congr_right hasWatched_request)
  | dec τ σ E ih =>
    let H' (x) := replaceOn p H₁ (H x)
    let result (x) (y : P.Ciphertext ⊕ Fin 448 → Bit) :=
      (know x).decrypt (H' x) (log x) (s x ∘ τ) (y ∘ inl)
    let query (x y) := (know x).finalQuery (s x ∘ τ) (result x y) y
    have hname : HasV W fun x => s x ∘ τ := fun _ => wires _
    refine Attains.mono (c := E.cost (h + 2 ^ 13) h' d + 386 + (h + 2 ^ 13) + 960 +
      (c + 3 * Nat.card P.Ciphertext + 3600) + e +
      (Nat.card (Fin 128) + Nat.card (Option (Fin 320 ⊕ P.Pk ⊕ Fin 320)) + 1)) ?_
      (by rw [CorruptingAttacker.cost]; revert price; count_bits)
    -- Find the user, undo Relabel and compute the digest.
    refine Attains.get memories.tables.users hname fun V₁ later₁ user => ?_
    refine (Supplies.relabel_and_digest linear longPrice digest true
      (seed := fun x => named (know x).userName (know x).seed (s x ∘ τ))
      (pk := fun x => named (know x).userName (know x).pk (s x ∘ τ)) (ct := fun x => s x ∘ σ)
      (fun i => user (some (inl i))) (fun i => user (some (inr (inl i)))) (fun _ => later₁ (wires _)) m long
      (fun x G y => ind ((caught x ∨ (know x).watched (saltAndPreKey (query x y))) ∨
        (know x).Catches dig (H' x) G E
          (Sum.elim (decapsAnswerFor (know x).userName (s x ∘ τ) (result x y) (H' x (query x y))) (s x)) (own x)
          (recordQuery (log x) (addChainSum P.chainLength (H' x) (query x y)) (H' x (query x y))))) _
      memories.holds_long fun V₂ m₁ long' y later₂ hy stored same => ?_).congr fun x => avg_congr fun G =>
        ind_congr ((or_congr_right (hasWatched_decaps.trans hasWatched_hash)).trans _root_.or_assoc.symm)
    have memories₁ := memories.change_long stored same
    -- Decrypt from the log.
    refine decrypt_from_log (hasV_later user later₂) short encryption memories₁.tables memories₁.holds_log
      (hasV_later hname fun g => later₂ (later₁ g)) (ct := fun x => y x ∘ inl) (fun _ => hy _) _ _
      fun V₃ later₃ hresult => ?_
    -- The final hash is treated like a hash query of her own.
    refine Attains.gates (finalQuery_cost (hasV_later user fun g => later₃ (later₂ g)) hresult
      (hasV_later hy later₃)) fun V₄ later₄ hquery => ?_
    have later : Later V₁ V₄ := fun g => later₄ (later₃ (later₂ g))
    refine handle_hash_query short memories₁.tables.fixed memories₁.tables.watched memories₁.holds_log
      (later (later₁ flag)) (hasV hquery) fun V₅ m₂ later₅ block flag' logged same₂ => ?_
    refine Attains.gates (answer_cost (hasV_later user fun g => later₅ (later g))
      (hasV_later hresult fun g => later₅ (later₄ g)) block) fun V later₆ answer => ?_
    exact ih (hasV_append (hasV answer) (hasV_later wires fun g => later₆ (later₅ (later (later₁ g)))))
      (later₆ flag') (memories₁.change_log logged same₂)

end ShannonKEM.Transform.Simulator
