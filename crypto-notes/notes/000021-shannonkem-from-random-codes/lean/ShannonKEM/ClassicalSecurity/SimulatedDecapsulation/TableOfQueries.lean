import ShannonKEM.ClassicalSecurity.HashChain.Shares
import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.InnerGame
/-!
# Answering decapsulation queries from the hash queries

The solver has no secret key. For each hash query it files the message and the pre-key under the salt and
the tag that the answer gives. To answer a decapsulation query, it looks up the salt and the tag, encrypts
the message that it finds there, and compares.

`RunReaches` says which events happen in the run that is answered in this way. The main result,
`run_iff_run_from_table`, is that this run has the same output as the real one, unless the attacker hashes
a bad input or guesses a tag.
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
variable {K C I ι : Type} {lm : ℕ}

/-! ## The table -/

/-- The positions of the *header* of a ciphertext: the salt, and the first 96 bytes of the tag. -/
abbrev HeaderPosition : Type := Fin 256 ⊕ Fin 768

/-- The table has an entry for each label and header. The bit `none` of an entry says whether it is
occupied. The other bits hold a salt and message, and a pre-key. -/
abbrev QueryTable (lm : ℕ) : Type :=
  (LabelPosition ⊕ HeaderPosition → Bit) → Option (SaltAndMessage lm ⊕ Fin 320) → Bit

/-- The header for the salt and message `w`, if the sender's randomness starts with the block `b`. -/
def headerOf (w : SaltAndMessage lm → Bit) (b : Block) : HeaderPosition → Bit :=
  Sum.elim (w ∘ inl) (tag b)

/-- The occupied entry with the salt and message `m` and the pre-key `k`. -/
def entryOfQuery (m : SaltAndMessage lm → Bit) (k : Bytes40) :
    Option (SaltAndMessage lm ⊕ Fin 320) → Bit :=
  fun o => o.elim 1 (Sum.elim m k)

/-- The salt and message in an entry. -/
def entryMessage (e : Option (SaltAndMessage lm ⊕ Fin 320) → Bit) : SaltAndMessage lm → Bit :=
  fun i => e (some (inl i))

/-- File the renamed query `q` with the answer `b`. If it does not have the right sum for its chain, it
empties the entry instead. -/
def recordQuery (asked : QueryTable lm) (q : HashInput lm → Bit) (b : Block) : QueryTable lm :=
  Function.update asked (Sum.elim (clearSum (q ∘ inl)) (headerOf (q ∘ inr) b))
    (if clearSum (q ∘ inl) = q ∘ inl then entryOfQuery (q ∘ inr) (first40 b) else fun _ => 0)

theorem recordQuery_apply {asked : QueryTable lm} {q b k} : recordQuery asked q b k =
    if k = Sum.elim (clearSum (q ∘ inl)) (headerOf (q ∘ inr) b) then
      if clearSum (q ∘ inl) = q ∘ inl then entryOfQuery (q ∘ inr) (first40 b) else fun _ => 0
    else asked k :=
  Function.update_apply ..

/-- A bit 1 and the pre-key, if the entry is occupied and the comparison `p` succeeds. Otherwise zeros. -/
def replyFromEntry (e : Option (SaltAndMessage lm ⊕ Fin 320) → Bit) (p : Prop) :
    Option (Fin 320) → Bit :=
  fun o => if e none = 1 ∧ p then o.elim 1 fun i => e (some (inr i)) else 0

theorem replyFromEntry_of_reject {e : Option (SaltAndMessage lm ⊕ Fin 320) → Bit} {p : Prop}
    (reject : ¬ (e none = 1 ∧ p)) : replyFromEntry e p = fun _ => 0 :=
  funext fun _ => ite_eq_right reject

/-! ## The run

Below, a hash query `q` of the attacker is read as `ρ q` and answered by `H`. For the decapsulation oracle
`k`, the first block of the sender's randomness has the label `coinLabel k`, and `encryptFor k` encrypts. -/

variable (ρ : (HashInput lm → Bit) → HashInput lm → Bit) (coinLabel : K → LabelPosition → Bit)
  (encryptFor : K → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit) (H : Hash lm)

/-- Look up the header of `c`, encrypt the message found there, and compare. -/
def answerFromTable (asked : QueryTable lm) (k : K) (c : HeaderPosition ⊕ C → Bit) :
    Option (Fin 320) → Bit :=
  replyFromEntry (asked (Sum.elim (coinLabel k) (c ∘ inl)))
    (encryptFor k (entryMessage (asked (Sum.elim (coinLabel k) (c ∘ inl)))) = c)

/-- In the run that is answered from the table, and before any hash query in `stop`, the attacker makes a
hash query in `p`, submits a ciphertext in `w`, or gives an output in `o`. -/
def RunReaches (p stop : (HashInput lm → Bit) → Prop) (w : (HeaderPosition ⊕ C → Bit) → Prop)
    (o : Bit → Prop) :
    {ι : Type} → InnerAttacker lm K (HeaderPosition ⊕ C) ι → (ι → Bit) → Memory → QueryTable lm → Prop
  | _, .out i, x, _, _ => o (x i)
  | _, .gate op i j M, x, m, asked => RunReaches p stop w o M (fun o => o.elim (op (x i) (x j)) x) m asked
  | _, .load r address _ M, x, m, asked =>
    RunReaches p stop w o M (Sum.elim (fun i => (m (r, address.map x)).getD i 0) x) m asked
  | _, .store r address word M, x, m, asked =>
    RunReaches p stop w o M x (fun p => if p = (r, address.map x) then word.map x else m p) asked
  | _, .hash σ M, x, m, asked =>
    p (ρ (x ∘ σ)) ∨ ¬ stop (ρ (x ∘ σ)) ∧
      RunReaches p stop w o M (Sum.elim (H (ρ (x ∘ σ))) x) m (recordQuery asked (ρ (x ∘ σ)) (H (ρ (x ∘ σ))))
  | _, .dec k σ M, x, m, asked =>
    w (x ∘ σ) ∨ RunReaches p stop w o M (Sum.elim (answerFromTable coinLabel encryptFor asked k (x ∘ σ)) x) m asked

/-- For every occupied entry under the label of an oracle, the hash input and the pre-key that it records
have the property `G`. -/
def EntriesSatisfy (G : (HashInput lm → Bit) → Bytes40 → Prop) (asked : QueryTable lm) : Prop :=
  ∀ k t, asked (Sum.elim (coinLabel k) t) none = 1 →
    G (Sum.elim (coinLabel k) (entryMessage (asked (Sum.elim (coinLabel k) t))))
      fun i => asked (Sum.elim (coinLabel k) t) (some (inr i))

theorem EntriesSatisfy.after_query {coinLabel : K → LabelPosition → Bit} {G} {asked : QueryTable lm} {q b}
    (old : EntriesSatisfy coinLabel G asked) (new : G q (first40 b)) :
    EntriesSatisfy coinLabel G (recordQuery asked q b) := by
  intro k t
  by_cases same : Sum.elim (coinLabel k) t = Sum.elim (clearSum (q ∘ inl)) (headerOf (q ∘ inr) b)
  · rw [recordQuery_apply, ite_eq_left same, (Sum.elim_eq_iff.1 same).1]
    split_ifs with rightSum
    · rw [rightSum]
      exact fun _ => (Sum.elim_comp_inl_inr q).symm ▸ new
    · exact fun occupied => absurd occupied zero_ne_one
  · rw [recordQuery_apply, ite_eq_right same]
    exact old k t

theorem EntriesSatisfy.of_empty_table (G) : EntriesSatisfy (lm := lm) coinLabel G fun _ _ => 0 :=
  fun _ _ occupied => absurd occupied zero_ne_one

variable {ρ coinLabel encryptFor H} {p stop : (HashInput lm → Bit) → Prop} {w : (HeaderPosition ⊕ C → Bit) → Prop}
  {o : Bit → Prop}

/-- An answer uses only the encryptions of messages that are in the table. -/
theorem answerFromTable_congr {encryptFor' : K → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit} {asked}
    (same : ∀ k m, ¬ p (Sum.elim (coinLabel k) m) → encryptFor' k m = encryptFor k m)
    (avoids : EntriesSatisfy coinLabel (fun q _ => ¬ p q) asked) (k c) :
    answerFromTable coinLabel encryptFor' asked k c = answerFromTable coinLabel encryptFor asked k c := by
  unfold answerFromTable
  by_cases occupied : asked (Sum.elim (coinLabel k) (c ∘ inl)) none = 1
  · rw [same _ _ (avoids _ _ occupied)]
  · rw [replyFromEntry_of_reject (mt And.left occupied), replyFromEntry_of_reject (mt And.left occupied)]

/-- Until the attacker hashes an input in `B`, her run depends neither on the values there nor on the
encryptions of those inputs. -/
theorem runReaches_congr {encryptFor' : K → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit} {H' : Hash lm}
    {B : (HashInput lm → Bit) → Prop}
    (sameHash : ∀ q, ¬ B q → H' q = H q)
    (sameEncryption : ∀ k m, ¬ B (Sum.elim (coinLabel k) m) → encryptFor' k m = encryptFor k m)
    (ends : ∀ q, B q → p q ∨ stop q) (M : InnerAttacker lm K (HeaderPosition ⊕ C) ι) :
    ∀ x m asked, EntriesSatisfy coinLabel (fun q _ => ¬ B q) asked →
      (RunReaches ρ coinLabel encryptFor' H' p stop w o M x m asked ↔ RunReaches ρ coinLabel encryptFor H p stop w o M x m asked) := by
  induction M with
  | out _ => exact fun _ _ _ _ => .rfl
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih => exact fun _ _ _ avoids => ih _ _ _ avoids
  | hash σ M ih =>
    intro x m asked avoids
    rw [RunReaches, RunReaches]
    by_cases inside : B (ρ (x ∘ σ))
    · rcases ends _ inside with reached | stopped
      · simp only [reached, true_or]
      · simp only [stopped, not_true_eq_false, false_and]
    · rw [sameHash _ inside, ih _ _ _ (avoids.after_query inside)]
  | dec k σ M ih =>
    intro x m asked avoids
    rw [RunReaches, RunReaches, ih _ _ _ avoids, answerFromTable_congr sameEncryption avoids]

/-- If at most one of the events `a i` happens, and each implies `c`, their number is at most `ind c`. -/
theorem sum_ind_le_of_unique [Fintype I] {a : I → Prop} {c : Prop} (unique : ∀ i k, a i → a k → i = k)
    (implies : ∀ i, a i → c) : ∑ i, ind (a i) ≤ ind c := by
  by_cases occurs : ∃ i, a i
  · obtain ⟨i, hi⟩ := occurs
    rw [Fintype.sum_eq_single i fun k other => ind_neg fun hk => other (unique _ _ hk hi)]
    exact ind_le (implies i)
  · rw [Fintype.sum_eq_zero _ fun i => ind_neg fun hi => occurs ⟨i, hi⟩]
    exact ind_nonneg _

/-- Every query costs at least `h`. So a run of cost `T` reaches at most `T / h` disjoint sets of queries. -/
theorem sum_runReaches_le_cost [Fintype I] {h d : ℕ} {stop : I → (HashInput lm → Bit) → Prop}
    (p : I → (HashInput lm → Bit) → Prop) (w : I → (HeaderPosition ⊕ C → Bit) → Prop)
    (hp : ∀ q i j, p i q → p j q → i = j) (hw : ∀ q i j, w i q → w j q → i = j) (hd : K → h ≤ d)
    (M : InnerAttacker lm K (HeaderPosition ⊕ C) ι) : ∀ x m asked,
      h * (∑ i, ind (RunReaches ρ coinLabel encryptFor H (p i) (stop i) (w i) NoEvent M x m asked)) ≤ M.cost h d := by
  -- One query reaches at most one more set.
  have query {now later all : I → Prop} {n total : ℕ} (unique : ∀ i j, now i → now j → i = j)
      (either : ∀ i, all i → now i ∨ later i) (rest : h * (∑ i, ind (later i)) ≤ n)
      (paid : n + h ≤ total) : h * (∑ i, ind (all i)) ≤ total := by
    have one := (sum_ind_le_of_unique unique fun _ _ => trivial).trans (ind_le_one True)
    have union := Finset.sum_le_sum (s := .univ) fun i _ => ind_or (either i)
    rw [Finset.sum_add_distrib] at union
    have paid : (n + h : ℚ) ≤ total := mod_cast paid
    calc h * ∑ i, ind (all i) ≤ h * (1 + ∑ i, ind (later i)) := by gcongr; linarith
      _ ≤ total := by linarith
  induction M with
  | out _ => simp [RunReaches, ind_neg]
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih =>
    exact fun _ _ _ => (ih _ _ _).trans (Nat.cast_le.2 (Nat.le_add_right ..))
  | hash σ M ih => exact fun x m asked => query (hp _) (fun _ => Or.imp_right And.right) (ih _ _ _) le_rfl
  | dec k σ M ih => exact fun x m asked => query (hw _) (fun _ => id) (ih _ _ _) (Nat.add_le_add_left (hd k) _)

/-- A run that reaches a union of sets reaches one of them. -/
theorem runReaches_exists {q : I → (HashInput lm → Bit) → Prop} {ok : I → Prop}
    (covered : ∀ d, p d → ∃ z, ok z ∧ q z d) (M : InnerAttacker lm K (HeaderPosition ⊕ C) ι) :
    ∀ x m asked, RunReaches ρ coinLabel encryptFor H p NoEvent NoEvent NoEvent M x m asked →
      ∃ z, ok z ∧ RunReaches ρ coinLabel encryptFor H (q z) NoEvent NoEvent NoEvent M x m asked := by
  induction M with
  | out _ => exact fun _ _ _ => False.elim
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih => exact fun _ _ _ later => ih _ _ _ later
  | hash σ M ih =>
    rintro x m asked (now | ⟨-, later⟩)
    · exact (covered _ now).imp fun _ => And.imp_right .inl
    · exact (ih _ _ _ later).imp fun _ => And.imp_right fun later => .inr ⟨id, later⟩
  | dec _ σ M ih =>
    rintro x m asked (never | later)
    · exact never.elim
    · exact (ih _ _ _ later).imp fun _ => And.imp_right .inr

/-- **The table is as good as the secret key.** The run with the hash function `H'` and the real oracles `D`
has the same output as the run that is answered from the table, provided that in the latter the attacker
hashes no input in `bad` or `bad'`, and submits no header before the hash query that yields it. -/
theorem run_iff_run_from_table {H' : Hash lm}
    {D : K → (HeaderPosition ⊕ C → Bit) → Option (Fin 320) → Bit} {bad bad' : (HashInput lm → Bit) → Prop}
    (sameHash : ∀ q, ¬ bad (ρ q) → H' q = H (ρ q))
    (labels : ∀ k, clearSum (coinLabel k) = coinLabel k)
    (headers : ∀ k m, encryptFor k m ∘ inl = headerOf m (H (Sum.elim (coinLabel k) m)))
    (noCollision : ∀ k m q, ¬ bad' (Sum.elim (coinLabel k) m) → coinLabel k = clearSum (q ∘ inl) →
      headerOf m (H (Sum.elim (coinLabel k) m)) = headerOf (q ∘ inr) (H q) → q = Sum.elim (coinLabel k) m)
    (accepts : ∀ k m, ¬ bad (Sum.elim (coinLabel k) m) → ¬ bad' (Sum.elim (coinLabel k) m) →
      D k (encryptFor k m) = fun o => o.elim 1 (first40 (H (Sum.elim (coinLabel k) m))))
    (rejects : ∀ k c, (∀ m, encryptFor k m ≠ c) → D k c = fun _ => 0)
    (M : InnerAttacker lm K (HeaderPosition ⊕ C) ι) :
    ∀ x m asked, EntriesSatisfy coinLabel (fun q y => ¬ bad q ∧ ¬ bad' q ∧ y = first40 (H q)) asked →
      ¬ RunReaches ρ coinLabel encryptFor H bad NoEvent NoEvent NoEvent M x m asked →
      ¬ RunReaches ρ coinLabel encryptFor H bad' NoEvent NoEvent NoEvent M x m asked →
      -- Every message is in the table already, or is hashed before its header is submitted.
      (∀ k μ, asked (Sum.elim (coinLabel k) (headerOf μ (H (Sum.elim (coinLabel k) μ)))) =
          entryOfQuery μ (first40 (H (Sum.elim (coinLabel k) μ))) ∨
        ¬ RunReaches ρ coinLabel encryptFor H NoEvent (· = Sum.elim (coinLabel k) μ)
          (· ∘ inl = headerOf μ (H (Sum.elim (coinLabel k) μ))) NoEvent M x m asked) →
      (M.run H' D x m = 1 ↔ RunReaches ρ coinLabel encryptFor H NoEvent NoEvent NoEvent (· = 1) M x m asked) := by
  induction M with
  | out _ => exact fun _ _ _ _ _ _ _ => .rfl
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih => exact fun _ _ _ => ih _ _ _
  | hash σ M ih =>
    intro x m asked good noBad noBad' filed
    have fine : ¬ bad (ρ (x ∘ σ)) := fun h => noBad (.inl h)
    have fine' : ¬ bad' (ρ (x ∘ σ)) := fun h => noBad' (.inl h)
    rw [InnerAttacker.run, sameHash _ fine, ih _ _ _ (good.after_query ⟨fine, fine', rfl⟩)
      (fun h => noBad (.inr ⟨id, h⟩)) (fun h => noBad' (.inr ⟨id, h⟩)) fun k μ => ?_]
    · exact ⟨fun h => .inr ⟨id, h⟩, fun h => h.elim False.elim And.right⟩
    by_cases hashed : ρ (x ∘ σ) = Sum.elim (coinLabel k) μ
    · -- This query files `μ`.
      rw [hashed]
      exact .inl <| recordQuery_apply.trans <|
        (ite_eq_left (congrArg (Sum.elim · _) (labels k).symm)).trans (ite_eq_left (labels k))
    · -- Any other query could overwrite the entry of `μ` only by a collision of tags.
      refine (filed k μ).imp (fun entry => ?_) fun notEarly h => notEarly (.inr ⟨hashed, h⟩)
      refine recordQuery_apply.trans ((ite_eq_right fun same => hashed ?_).trans entry)
      have noTwin := (good k _ (by rw [entry]; rfl)).2.1
      rw [entry] at noTwin
      exact noCollision k μ _ noTwin (Sum.elim_eq_iff.1 same).1 (Sum.elim_eq_iff.1 same).2
  | dec k σ M ih =>
    intro x m asked good noBad noBad' filed
    have sameAnswer : D k (x ∘ σ) = answerFromTable coinLabel encryptFor asked k (x ∘ σ) := by
      by_cases found : asked (Sum.elim (coinLabel k) ((x ∘ σ) ∘ inl)) none = 1 ∧
          encryptFor k (entryMessage (asked (Sum.elim (coinLabel k) ((x ∘ σ) ∘ inl)))) = x ∘ σ
      · -- The ciphertext encrypts a good message of the table, so the recipient accepts it.
        obtain ⟨fine, fine', preKey⟩ := good k _ found.1
        have real := accepts k _ fine fine'
        rw [found.2, ← preKey] at real
        exact real.trans (funext fun _ => (ite_eq_left found).symm)
      · -- It encrypts no message at all, since that message would be in the table.
        refine (rejects k _ fun μ encrypts => ?_).trans (replyFromEntry_of_reject found).symm
        have header := headers k μ
        rw [encrypts] at header
        rcases filed k μ with entry | notEarly
        · exact found (by rw [header, entry]; exact ⟨rfl, encrypts⟩)
        · exact notEarly (.inl header)
    rw [InnerAttacker.run, sameAnswer, ih _ _ _ good (fun h => noBad (.inr h)) (fun h => noBad' (.inr h))
      fun k μ => (filed k μ).imp_right fun notEarly h => notEarly (.inr h)]
    exact ⟨.inr, fun h => h.elim False.elim id⟩

/-! ## The table that the solver stores

The solver does not know whether a query has the right sum for its chain. So it files every query, together
with its third field, and checks that field only when it encrypts. -/

/-- A table whose entries also hold a third field. -/
abbrev StoredTable (lm : ℕ) : Type :=
  (LabelPosition ⊕ HeaderPosition → Bit) → Option (SaltAndMessage lm ⊕ Fin 320) ⊕ Fin 256 → Bit

/-- File the query `q`, as the attacker made it, with the answer `b`. -/
def storeQuery (lc : StoredTable lm) (q : HashInput lm → Bit) (b : Block) : StoredTable lm :=
  Function.update lc (Sum.elim (clearSum (q ∘ inl)) (headerOf (q ∘ inr) b))
    (Sum.elim (entryOfQuery (q ∘ inr) (first40 b)) (chainField q))

/-- The table that a stored table stands for: the entries that have the right sum. -/
def readStored (n : ℕ) (H : Hash lm) (lc : StoredTable lm) : QueryTable lm := fun k =>
  let q := addChainSum n H
    (Sum.elim (Sum.elim ((k ∘ inl) ∘ inl) (lc k ∘ inr)) (entryMessage (lc k ∘ inl)))
  if clearSum (q ∘ inl) = q ∘ inl then lc k ∘ inl else fun _ => 0

theorem readStored_empty {n} : readStored n H (fun _ _ => 0) = fun _ _ => 0 :=
  funext fun _ => ite_self _

/-- Storing a query has the effect of recording its renamed form. -/
theorem readStored_storeQuery {n} {lc : StoredTable lm} {q b} :
    readStored n H (storeQuery lc q b) = recordQuery (readStored n H lc) (addChainSum n H q) b := by
  funext k
  rw [recordQuery, clearSum_addChainSum, addChainSum_other_fields.2, Function.update_apply]
  by_cases same : k = Sum.elim (clearSum (q ∘ inl)) (headerOf (q ∘ inr) b)
  · have entry : storeQuery lc q b k = _ := (Function.update_apply ..).trans (ite_eq_left same)
    rw [ite_eq_left same, readStored, entry, same, ← clearSum_addChainSum (n := n) (H := H) (q := q)]
    -- The input that is put together from the new entry is `q` itself.
    have input := (congrArg (fun y => Sum.elim (Sum.elim y (chainField q)) (q ∘ inr))
      (addChainSum_other_fields (n := n) (H := H) (q := q)).1).trans (withChainField_self q)
    exact congrArg (fun y => if clearSum (addChainSum n H y ∘ inl) = addChainSum n H y ∘ inl
      then entryOfQuery (q ∘ inr) (first40 b) else fun _ => 0) input
  · have entry : storeQuery lc q b k = lc k := Function.update_of_ne same ..
    rw [ite_eq_right same, readStored, readStored, entry]

/-- The solver gives the right answer if it takes the stored entry as it is, and encrypts with the hash
function that is spoiled for all other sums. -/
theorem replyFromEntry_readStored (P : Encryption lm) (lc : StoredTable lm) (a pk)
    (c : P.Ciphertext → Bit) :
    let k := Sum.elim (streamLabel 5 0 a) (c ∘ inl)
    let H' := spoiledHash H (lc k ∘ inr) (c (inl (inr 0)) + 1)
    replyFromEntry (readStored P.chainLength H lc k)
        (P.encryptWith H a pk (P.coins H a (entryMessage (readStored P.chainLength H lc k)))
          (entryMessage (readStored P.chainLength H lc k)) = c) =
      replyFromEntry (lc k ∘ inl)
        (P.encryptWith H' a pk (P.coins H' a (entryMessage (lc k ∘ inl)))
          (entryMessage (lc k ∘ inl)) = c) := by
  intro k H'
  have entry : readStored P.chainLength H lc k =
      if SameSum (chainSum H a (entryMessage (lc k ∘ inl)) P.chainLength) (lc k ∘ inr) then lc k ∘ inl
      else fun _ => 0 := by
    refine if_congr ?_ rfl rfl
    let q := hashInput 5 0 a (lc k ∘ inr) (entryMessage (lc k ∘ inl))
    show clearSum (addChainSum P.chainLength H q ∘ inl) = addChainSum P.chainLength H q ∘ inl ↔ _
    rw [addChainSum, ite_eq_left ((hasUse_hashInput (by decide)).2 rfl), clearSum_eq_self_iff]
    exact forall₂_congr fun i _ => CharTwo.add_eq_zero.trans eq_comm
  rw [propext (encrypt_spoiledHash_eq_iff P H a pk _ _ c (by simp)), entry]
  split_ifs with rightSum
  · rw [propext (and_iff_right rightSum)]
  · rw [replyFromEntry_of_reject (by simp), replyFromEntry_of_reject fun h => rightSum h.2.1]

end ShannonKEM.Transform
