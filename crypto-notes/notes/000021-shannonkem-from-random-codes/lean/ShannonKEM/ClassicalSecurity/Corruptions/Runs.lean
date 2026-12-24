import ShannonKEM.ClassicalSecurity.Corruptions.QueryTrees
/-!
# Runs of a tree of queries

A run depends only on the answers to the queries that it makes, and the attacker's cost limits their
number. So a run that answers decapsulation queries from the table of hash queries knows nothing of the
hash values that she has not asked for. The main result, `runTree_eq_run_from_table`, says when such a run
is the real one.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Corruptions
open Classical Sum
variable {lm h h1 h' d : ℕ} {B C I ι : Type} {H H' H0 : Hash lm}
  {ρ : (HashInput lm → Bit) → HashInput lm → Bit} {G : LongHash B}
  {A A' : Request → Name → RequestAnswer → Bit}

/-! ## An attacker and her tree -/

/-- The number of hash queries and decapsulation queries in a list. -/
def numQueries : List (QueryMade lm C) → ℕ
  | [] => 0
  | .ask _ _ :: l => numQueries l
  | .call _ :: l => numQueries l + 1
  | .dec _ :: l => numQueries l + 1

section
variable {un : Name → (C → Bit) → C → Bit} {pt : Name → (C → Bit) → InnerAnswer → HashInput lm → Bit}
  {say : Name → InnerAnswer → Block → DecapsAnswer → Bit}

/-- The attacker and her tree have the same output and make the same requests, if her decapsulation
oracle is `D` followed by the final hash. -/
theorem run_eq_runTree {D : Name → (C → Bit) → InnerAnswer} {oracle : Name → (C → Bit) → DecapsAnswer → Bit}
    (factors : oracle = fun v y => say v (D v (un v y)) (H (pt v (un v y) (D v (un v y)))))
    (E : CorruptingAttacker lm B C ι) (x m table) :
    (E.run H G oracle A x m).1 = (runTree ρ H (fun _ => D) A (queryTreeOf G un pt say E x m) table).1 ∧
      ∀ k v, (k, v) ∈ (E.run H G oracle A x m).2 ↔
        .ask k v ∈ (runTree ρ H (fun _ => D) A (queryTreeOf G un pt say E x m) table).2 := by
  subst factors
  have skip {k v} {query : QueryMade lm C} {l} (other : QueryMade.ask k v ≠ query) :
      QueryMade.ask k v ∈ l ↔ QueryMade.ask k v ∈ query :: l := by simp [other]
  induction E generalizing m table with
  | out _ => exact ⟨rfl, fun _ _ => ⟨nofun, nofun⟩⟩
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih | long _ _ ih => exact ih _ _ _
  | hash _ _ ih => exact ⟨(ih _ _ _).1, fun k v => ((ih _ _ _).2 k v).trans (skip nofun)⟩
  | dec _ _ _ ih =>
    refine ⟨(ih _ _ _).1, fun k v => ((ih _ _ _).2 k v).trans (.trans (skip ?_) (skip ?_))⟩ <;> nofun
  | ask _ _ _ ih =>
    exact ⟨(ih _ _ _).1, fun k v =>
      List.mem_cons.trans ((or_congr (by simp) ((ih _ _ _).2 k v)).trans List.mem_cons.symm)⟩

/-- She pays at least `h` for each query of her tree. A decapsulation is two of them. -/
theorem mul_numQueries_le_cost (D) (hash_price : h ≤ h1) (decaps_price : 2 * h ≤ d) (E : CorruptingAttacker lm B C ι) :
    ∀ x m lg, h * numQueries (runTree ρ H D A (queryTreeOf G un pt say E x m) lg).2 ≤ E.cost h1 h' d := by
  induction E <;> intro x m table
  case out => exact le_rfl
  case gate ih | load ih | store ih | long ih | ask ih => exact (ih _ _ _).trans (Nat.le_add_right ..)
  case hash ih => exact Nat.add_le_add (ih _ _ _) hash_price
  case dec ih =>
    refine (Nat.add_le_add_right (Nat.add_le_add_right (ih _ _ _) h) h).trans ?_
    rw [CorruptingAttacker.cost]
    omega

end

/-- A run depends only on the hash values and the answers that it asks for. -/
theorem runTree_congr (D : QueryTable lm → Name → (C → Bit) → InnerAnswer) (t : QueryTree lm C) (table : QueryTable lm)
    (same_hashes : ∀ q, .call q ∈ (runTree ρ H D A t table).2 → H' q = H q)
    (same_answers : ∀ k x, .ask k x ∈ (runTree ρ H D A t table).2 → A' k x = A k x) :
    runTree ρ H' D A' t table = runTree ρ H D A t table := by
  induction t generalizing table with
  | ret _ => rfl
  | hash q k ih =>
    rw [runTree, runTree, same_hashes q (.head _), ih _ _ (fun _ later => same_hashes _ (.tail _ later))
      fun _ _ later => same_answers _ _ (.tail _ later)]
  | dec x c k ih =>
    rw [runTree, runTree, ih _ _ (fun _ later => same_hashes _ (.tail _ later))
      fun _ _ later => same_answers _ _ (.tail _ later)]
  | ask κ x k ih =>
    rw [runTree, runTree, same_answers κ x (.head _), ih _ _ (fun _ later => same_hashes _ (.tail _ later))
      fun _ _ later => same_answers _ _ (.tail _ later)]

/-! ## Events in a run -/

/-- The list has a hash query in `p` or a decapsulation query in `w`, and no hash query before it is in
`stop`. -/
def QueriedBefore (p stop : (HashInput lm → Bit) → Prop) (w : (C → Bit) → Prop) : List (QueryMade lm C) → Prop
  | [] => False
  | .ask _ _ :: l => QueriedBefore p stop w l
  | .call q :: l => p q ∨ ¬ stop q ∧ QueriedBefore p stop w l
  | .dec c :: l => w c ∨ QueriedBefore p stop w l

theorem queriedBefore_iff_exists {p : (HashInput lm → Bit) → Prop} :
    ∀ l : List (QueryMade lm C), QueriedBefore p NoEvent NoEvent l ↔ ∃ q, .call q ∈ l ∧ p q
  | [] => ⟨nofun, nofun⟩
  | .ask _ _ :: l | .dec _ :: l | .call _ :: l => by simp [QueriedBefore, queriedBefore_iff_exists l]

/-- If no query belongs to two of the events, then at most as many events happen as there are
queries. -/
theorem sum_queriedBefore_le [Fintype I] {stop : I → (HashInput lm → Bit) → Prop}
    (p : I → (HashInput lm → Bit) → Prop) (w : I → (C → Bit) → Prop)
    (p_disjoint : ∀ q i j, p i q → p j q → i = j) (w_disjoint : ∀ c i j, w i c → w j c → i = j)
    (l : List (QueryMade lm C)) : ∑ i, ind (QueriedBefore (p i) (stop i) (w i) l) ≤ numQueries l := by
  have one_more {now later either : I → Prop} {n : ℕ} (unique : ∀ i j, now i → now j → i = j)
      (split : ∀ i, either i → now i ∨ later i) (rest : ∑ i, ind (later i) ≤ n) :
      ∑ i, ind (either i) ≤ (n + 1 : ℕ) := by
    have first := cast_card_le (α := Subtype now) (fun _ => ()) fun i j _ =>
      Subtype.ext (unique _ _ i.2 j.2)
    rw [cast_card_subtype, Nat.card_unique (α := Unit)] at first
    calc _ ≤ ∑ i, (ind (now i) + ind (later i)) := Finset.sum_le_sum fun i _ => ind_or (split i)
      _ ≤ _ := by rw [Finset.sum_add_distrib, Nat.cast_add]; linarith
  induction l with
  | nil => exact (Fintype.sum_eq_zero _ fun _ => ind_neg id).le
  | cons query l ih =>
    cases query with
    | ask _ _ => exact ih
    | call q => exact one_more (p_disjoint q) (fun _ => Or.imp_right And.right) ih
    | dec c => exact one_more (w_disjoint c) (fun _ => id) ih

/-- The union bound for a fixed list of queries and a random set of hash inputs. -/
theorem pr_queriedBefore_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Ω → (HashInput lm → Bit) → Prop) {c : ℚ}
    (nonneg : 0 ≤ c) (unlikely : ∀ q, (Pr fun ω => p ω q) ≤ c) (l : List (QueryMade lm C)) :
    (Pr fun ω => QueriedBefore (p ω) NoEvent NoEvent l) ≤ numQueries l * c := by
  induction l with
  | nil => exact avg_le_const fun _ => (ind_neg id).trans_le (by positivity)
  | cons query l ih =>
    cases query with
    | ask _ _ => exact ih
    | call q =>
      calc _ ≤ avg fun ω => ind (p ω q) + ind (QueriedBefore (p ω) NoEvent NoEvent l) :=
            avg_le fun _ => ind_or (Or.imp_right And.right)
        _ ≤ c + numQueries l * c := (avg_add ..).trans_le (add_le_add (unlikely q) ih)
        _ = _ := by rw [numQueries]; push_cast; ring
    | dec _ =>
      calc _ ≤ Pr fun ω => QueriedBefore (p ω) NoEvent NoEvent l := avg_le fun _ => ind_le (Or.resolve_left · id)
        _ ≤ _ := by rw [numQueries]; push_cast; linarith

/-! ## Decapsulation from the table of hash queries

The user `x` encrypts the salt and message `μ` as `En x μ`, with coins that are hashed from `nm x` and `μ`.
The attacker may submit the ciphertext `c` to that user if `g x c`. -/

variable {nm : Name → LabelPosition → Bit} {En En' : Name → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit}
  {g : Name → (HeaderPosition ⊕ C → Bit) → Prop} {p stop : (HashInput lm → Bit) → Prop} {w : (HeaderPosition ⊕ C → Bit) → Prop}

/-- Answer an allowed decapsulation query from the table, and reject the others. -/
def lookUpIf (g : Name → (HeaderPosition ⊕ C → Bit) → Prop) (nm : Name → LabelPosition → Bit)
    (En : Name → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit) (table : QueryTable lm) (x : Name)
    (c : HeaderPosition ⊕ C → Bit) : InnerAnswer :=
  if g x c then answerFromTable nm En table x c else fun _ => 0

/-- Until a run hashes an input in `Z`, it does not depend on the hash values there, nor on the
encryptions that are made from them. The table lists these inputs in the set `Z'`. -/
theorem queriedBefore_congr {Z Z' : (HashInput lm → Bit) → Prop} (listed : ∀ q, ¬ Z q → ¬ Z' (ρ q))
    (same_hashes : ∀ q, ¬ Z q → H' q = H q)
    (same_ciphertexts : ∀ x μ, ¬ Z' (Sum.elim (nm x) μ) → En' x μ = En x μ)
    (decisive : ∀ q, Z q → p q ∨ stop q) (t : QueryTree lm (HeaderPosition ⊕ C)) (table : QueryTable lm)
    (not_yet : EntriesSatisfy nm (fun q _ => ¬ Z' q) table) :
    QueriedBefore p stop w (runTree ρ H' (lookUpIf g nm En') A t table).2 ↔
      QueriedBefore p stop w (runTree ρ H (lookUpIf g nm En) A t table).2 := by
  induction t generalizing table with
  | ret _ => exact .rfl
  | ask _ _ _ ih => exact ih _ _ not_yet
  | hash q k ih =>
    by_cases inside : Z q
    · -- This query decides the event in both runs.
      rcases decisive q inside with happens | stops
      · exact iff_of_true (.inl happens) (.inl happens)
      · exact or_congr_right (iff_of_false (fun rest => rest.1 stops) fun rest => rest.1 stops)
    · rw [runTree, runTree, same_hashes q inside]
      exact or_congr .rfl (and_congr .rfl (ih _ _ (not_yet.after_query (listed q inside))))
  | dec x c k ih =>
    have same_answer : lookUpIf g nm En' table x c = lookUpIf g nm En table x c :=
      congrArg (ite _ · _) (answerFromTable_congr same_ciphertexts not_yet x c)
    rw [runTree, runTree, same_answer]
    exact or_congr .rfl (ih _ _ not_yet)

/-- The oracle `D` inverts the encryptions `En`, whose tags and pre-keys are hashed by `H0`, except at the
`bad` hash inputs. -/
structure InvertsExceptAt (D : Name → (HeaderPosition ⊕ C → Bit) → InnerAnswer) (g : Name → (HeaderPosition ⊕ C → Bit) → Prop)
    (nm : Name → LabelPosition → Bit) (En : Name → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit) (H0 : Hash lm)
    (bad : (HashInput lm → Bit) → Prop) : Prop where
  /-- The field for the sum of the chain is zero in the label of each user. -/
  label : ∀ x, clearSum (nm x) = nm x
  /-- A ciphertext starts with its salt and its tag. -/
  header : ∀ x μ, En x μ ∘ inl = headerOf μ (H0 (Sum.elim (nm x) μ))
  /-- No other hash input has the same place in the table. -/
  unique : ∀ x μ q, g x (En x μ) → ¬ bad (Sum.elim (nm x) μ) → nm x = clearSum (q ∘ inl) →
    headerOf μ (H0 (Sum.elim (nm x) μ)) = headerOf (q ∘ inr) (H0 q) → q = Sum.elim (nm x) μ
  /-- An allowed encryption is answered with its pre-key. -/
  accepts : ∀ x μ, g x (En x μ) → ¬ bad (Sum.elim (nm x) μ) →
    D x (En x μ) = fun o => o.elim 1 (first40 (H0 (Sum.elim (nm x) μ)))
  /-- Everything else is rejected. -/
  rejects : ∀ x c, (g x c → ∀ μ, En x μ ≠ c) → D x c = fun _ => 0

/-- The table has the entry for the hash query with this label, salt and message. -/
def HasEntryFor (H0 : Hash lm) (table : QueryTable lm) (label : LabelPosition → Bit) (μ : SaltAndMessage lm → Bit) : Prop :=
  table (Sum.elim label (headerOf μ (H0 (Sum.elim label μ)))) = entryOfQuery μ (first40 (H0 (Sum.elim label μ)))

section
variable {D : Name → (HeaderPosition ⊕ C → Bit) → InnerAnswer} {bad : (HashInput lm → Bit) → Prop}

/-- A true table without bad entries gives the real answer, unless the query is an encryption of a
message that has not been hashed. -/
theorem InvertsExceptAt.eq_lookUpIf (inverts : InvertsExceptAt D g nm En H0 bad) {table : QueryTable lm} {x c}
    (sound : EntriesSatisfy nm (fun q y => ¬ bad q ∧ y = first40 (H0 q)) table)
    (hashed : g x c → ∀ μ, En x μ = c → HasEntryFor H0 table (nm x) μ) :
    D x c = lookUpIf g nm En table x c := by
  by_cases allowed : g x c
  case neg => exact (inverts.rejects x c (absurd · allowed)).trans (ite_eq_right allowed).symm
  rw [lookUpIf, ite_eq_left allowed]
  by_cases found : table (Sum.elim (nm x) (c ∘ inl)) none = 1 ∧
      En x (entryMessage (table (Sum.elim (nm x) (c ∘ inl)))) = c
  · -- The table has a message that encrypts to `c`. Both answer with its pre-key.
    obtain ⟨good, pre_key⟩ := sound x _ found.1
    have accepted := inverts.accepts x _ (found.2.symm ▸ allowed) good
    rw [found.2, ← pre_key] at accepted
    exact accepted.trans (funext fun _ => (ite_eq_left found).symm)
  · -- Otherwise `c` is not an encryption at all, and both reject.
    refine (inverts.rejects x c fun _ μ encrypts => found ?_).trans (funext fun _ => (ite_eq_right found).symm)
    have header := inverts.header x μ
    rw [encrypts] at header
    rw [header, show table _ = _ from hashed allowed μ encrypts]
    exact ⟨rfl, encrypts⟩

/-- **The run from the table is the real run**, provided that the attacker never hashes a bad input, and
never submits the salt and tag of a message before she has hashed it. -/
theorem runTree_eq_run_from_table (inverts : InvertsExceptAt D g nm En H0 bad)
    (through : ∀ q, H q = H0 (ρ q)) (t : QueryTree lm (HeaderPosition ⊕ C)) (table : QueryTable lm)
    (sound : EntriesSatisfy nm (fun q y => ¬ bad q ∧ y = first40 (H0 q)) table)
    (no_bad_query : ¬ QueriedBefore (fun q => bad (ρ q)) NoEvent NoEvent (runTree ρ H (lookUpIf g nm En) A t table).2)
    (no_guessed_tag : ∀ x μ, g x (En x μ) → HasEntryFor H0 table (nm x) μ ∨
      ¬ QueriedBefore NoEvent (fun q => ρ q = Sum.elim (nm x) μ) (· ∘ inl = headerOf μ (H0 (Sum.elim (nm x) μ)))
        (runTree ρ H (lookUpIf g nm En) A t table).2) :
    runTree ρ H (fun _ => D) A t table = runTree ρ H (lookUpIf g nm En) A t table := by
  induction t generalizing table with
  | ret _ => rfl
  | ask _ _ _ ih => rw [runTree, runTree, ih _ _ sound no_bad_query no_guessed_tag]
  | hash q _ ih =>
    rw [runTree, runTree, ih _ _ (sound.after_query ⟨fun is_bad => no_bad_query (.inl is_bad), congrArg first40 (through q)⟩)
      (fun later => no_bad_query (.inr ⟨id, later⟩)) fun x μ allowed => ?_]
    by_cases this_message : ρ q = Sum.elim (nm x) μ
    · -- The query makes the entry for this message.
      rw [through, this_message]
      exact .inl <| recordQuery_apply.trans <|
        (ite_eq_left (congrArg (Sum.elim · _) (inverts.label x).symm)).trans (ite_eq_left (inverts.label x))
    -- Any other query leaves that entry alone.
    refine (no_guessed_tag x μ allowed).imp (fun entry => ?_)
      fun never later => never (.inr ⟨this_message, later⟩)
    unfold HasEntryFor at entry
    have good := (sound x _ (by rw [entry]; rfl)).1
    rw [entry] at good
    refine recordQuery_apply.trans ((ite_eq_right fun same_place => this_message ?_).trans entry)
    obtain ⟨same_label, same_header⟩ := Sum.elim_eq_iff.1 same_place
    exact inverts.unique x μ _ allowed good same_label (same_header.trans (congrArg _ (through q)))
  | dec x c _ ih =>
    have same_answer : D x c = lookUpIf g nm En table x c := inverts.eq_lookUpIf sound <| by
      rintro allowed μ rfl
      exact (no_guessed_tag x μ allowed).resolve_right fun never => never (.inl (inverts.header x μ))
    rw [runTree, runTree, same_answer, ih _ _ sound (fun later => no_bad_query (.inr later))
      fun x μ allowed => (no_guessed_tag x μ allowed).imp_right fun never later => never (.inr later)]

end

/-! ## The hash chain -/

/-- The hash queries in a list, each in the form `ρ q` in which it enters the table. -/
def hashQueriesIn (ρ : (HashInput lm → Bit) → HashInput lm → Bit) :
    List (QueryMade lm C) → List (HashInput lm → Bit)
  | [] => []
  | .ask _ _ :: l => hashQueriesIn ρ l
  | .call q :: l => ρ q :: hashQueriesIn ρ l
  | .dec _ :: l => hashQueriesIn ρ l

theorem occursBefore_hashQueriesIn :
    ∀ l : List (QueryMade lm C), QueriedBefore (fun q => p (ρ q)) NoEvent NoEvent l → OccursBefore p NoEvent (hashQueriesIn ρ l)
  | [], queried => queried
  | .ask _ _ :: l, queried => occursBefore_hashQueriesIn l queried
  | .call _ :: l, queried => queried.imp_right fun later => ⟨id, occursBefore_hashQueriesIn l later.2⟩
  | .dec _ :: l, queried => occursBefore_hashQueriesIn l (queried.resolve_left id)

theorem countQueries_hashQueriesIn_le (l : List (QueryMade lm C)) : countQueries p (hashQueriesIn ρ l) ≤ numQueries l := by
  induction l with
  | nil => exact le_rfl
  | cons query l ih =>
    cases query with
    | ask _ _ => exact ih
    | call q =>
      rw [hashQueriesIn, countQueries, numQueries, Nat.cast_succ]
      linarith [ind_le_one (p (ρ q))]
    | dec _ => exact ih.trans (Nat.cast_le.2 (Nat.le_succ _))

/-- A run from the table rarely ends the chain of `x` without computing its step `j`. Here `t` runs over the
shifts of the share of that step, which change only the encryption of `x` itself. -/
theorem fewEarlyHits_runTree {n j : ℕ} {x : Bytes40 × (SaltAndMessage lm → Bit)} (step : j < n)
    (short : n < 2 ^ 56) {shifted : (Fin 208 → Bit) → Name → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit}
    (others : ∀ t k μ, ¬ EndsChain x (Sum.elim (nm k) μ) → shifted t k μ = En k μ) (y : QueryTree lm (HeaderPosition ⊕ C)) :
    ∀ table shifts, EntriesSatisfy nm (fun q _ => ¬ EndsChain x q) table →
      FewEarlyHits x j shifts fun t => hashQueriesIn (addChainSum n (shiftedHash x n j t H))
        (runTree (addChainSum n (shiftedHash x n j t H)) (unchained n (shiftedHash x n j t H)) (lookUpIf g nm (shifted t)) A y table).2 := by
  induction y <;> intro table shifts not_yet
  case ret => exact .of_no_hit fun _ _ => id
  case ask ih => exact ih _ _ _ not_yet
  case hash q k ih =>
    exact .hash_query step short (fun answer table t => hashQueriesIn (addChainSum n (shiftedHash x n j t H))
      (runTree (addChainSum n (shiftedHash x n j t H)) (unchained n (shiftedHash x n j t H)) (lookUpIf g nm (shifted t)) A (k answer) table).2)
      not_yet ih
  case dec v c k ih =>
    refine (ih (lookUpIf g nm En table v c) table shifts not_yet).congr fun t _ => ?_
    have same_answer : lookUpIf g nm (shifted t) table v c = lookUpIf g nm En table v c :=
      congrArg (ite _ · _) (answerFromTable_congr (others t) not_yet v c)
    rw [runTree, same_answer]
    rfl

end ShannonKEM.Transform.Corruptions
