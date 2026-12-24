import ShannonKEM.ClassicalSecurity.Corruptions.SimulatedRun
/-!
# An eavesdropper can simulate the game with corruptions

The simulator is given the public keys and some of the ciphertexts. It makes the other ciphertexts and
their shared keys itself, writes its tables, and runs the attacker. It needs no decapsulation oracle
(`simulate_corrupting_attacker`).
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Simulator
open Classical Sum Cca Corruptions
set_option maxRecDepth 20000
variable {X K C I O : Type} {lm h d c U S : ℕ} {μ : (X → ℚ) → ℚ} {H : X → Hash lm}
  {D : X → K → (C → Bit) → Option (Fin 320) → Bit} {P : Encryption lm} {W : Wires X} {m : X → Memory}
  {v : X → ℚ} {p : (HashInput lm → Bit) → Prop} {H₁ : Hash lm}

/-! ## Strings that take no gates -/

section
omit [KeyLength]

theorem named_of_name {names : I → Name} (distinct : ∀ i j, names i = names j → i = j) (f : I → O → Bit)
    (i : I) : named names f (names i) = f i :=
  have used : ∃ j, names j = names i := ⟨i, rfl⟩
  (dite_eq_left used).trans (congrArg f (distinct _ _ used.choose_spec))

theorem named_of_unused {names : I → Name} (f : I → O → Bit) {x : Name}
    (unused : ¬ ∃ i, True ∧ names i = x) : named names f x = fun _ => 0 :=
  dite_eq_right fun ⟨i, same⟩ => unused ⟨i, trivial, same⟩

theorem hasV_either (choice : Prop) {a b : X → I → Bit} (ha : HasV W a) (hb : HasV W b) :
    HasV W fun x => if choice then a x else b x := by
  by_cases h : choice <;> simpa only [h, ite_true, ite_false]

theorem hasV_always {event : X → Prop} (always : ∀ x, event x) :
    HasV W fun x (_ : Unit) => bit (event x) := by
  simp only [fun x => bit_one.2 (always x)]
  exact fun _ => .const 1

end

/-- A shared key, padded with zeros to the answer to a request. -/
theorem hasV_paddedKey {names : Fin S → Name} (distinct : ∀ s s', names s = names s' → s = s')
    {keys : X → Fin S → SharedKey} (hkeys : HasM W keys) (s : Fin S) :
    HasV W fun x => named names (fun s => (Sum.elim (fun i => bitAt (keys x s) i)
      fun i => bitAt (keys x s) (320 + i) : RequestAnswer → Bit)) (names s) := by
  simp only [named_of_name distinct]
  exact hasV_append (fun _ => Gates.has_bit (hkeys s) _) fun _ => Gates.has_bit (hkeys s) _

/-! ## Before the run -/

/-- The block that holds a pre-key costs a chain and one more query. -/
theorem compute_preKey (short : lm ≤ 320) (fixed : HoldsTable [2] m fun _ => fixedValues p H₁)
    {seed : X → Bytes40} (hseed : HasV W seed) (w : SaltAndMessage lm → Bit) (κ : ℕ) :
    CanCompute μ H D h d (h + 4482 + κ * (h + 2 ^ 13)) W m fun x =>
      replaceOn p H₁ (H x) (hashInput 5 0 (seed x) (chainSum (replaceOn p H₁ (H x)) (seed x) w κ) w) := by
  refine ((CanHash.chain (H' := fun x => replaceOn p H₁ (H x)) hseed w
    (fun _ _ => hash_through_table short fixed) κ).mono (Nat.mul_le_mul_left κ (by omega))).bind
    fun V later chain => ?_
  exact hash_through_table short fixed (CanHash.hasV_hashInput
    (y := fun x => chainSum (replaceOn p H₁ (H x)) (seed x) w κ) (hasV_later hseed later)
    (fun i => chain (inr i)) 5 0 w)

/-- Write the tables of the watched queries, the users, the challenges and the answers to requests.
The simulator watches for the salt of each `given` ciphertext together with its `preKey`. -/
theorem write_tables [Fintype P.Pk] [Fintype P.Ct] (fixed : HoldsTable [2] m fun _ => fixedValues p H₁)
    (empty : EmptyFrom 3 m) {userName : Fin U → Name} {ctName : Fin S → Name}
    (usersDistinct : ∀ u u', userName u = userName u' → u = u')
    (ctsDistinct : ∀ s s', ctName s = ctName s' → s = s') (recipient : Fin S → Fin U) (ζ : Fin U → Bytes40)
    (keySeeds : Fin U → RequestAnswer → Bit) (given : Fin S → Prop) {seed : X → Fin U → Bytes40}
    {pk : X → Fin U → P.Pk → Bit} {ct : X → Fin S → P.Ciphertext → Bit} {salt : X → Fin S → Fin 256 → Bit}
    {preKey : X → Fin S → Bytes40} {sent shown : X → Fin S → SharedKey} (hseed : HasM W seed)
    (hpk : HasM W pk) (hct : HasM W ct) (hsalt : HasM W salt) (hpreKey : HasM W preKey)
    (hsent : HasM W sent) (hshown : HasM W shown)
    (next : ∀ m', HoldsTables m' p H₁ (fun x =>
        { userName, recipient, seed := seed x, pk := pk x, ζ, ct := ct x
          answers := answerRequest userName ctName keySeeds (sent x) (shown x)
          watched := fun q => ∃ s, given s ∧ salt x s = q ∘ inl ∧ preKey x s = q ∘ inr }) →
      OnlyChangesFrom 3 m m' → Attains μ H D h d c W m' v) :
    Attains μ H D h d (c + (S * (Nat.card P.Ciphertext + 2246) + U * (Nat.card P.Pk + 1539))) W m v := by
  let answers (x) := answerRequest userName ctName keySeeds (sent x) (shown x)
  refine Attains.mono (c := c + Nat.card (Fin S) * 769 + Nat.card (Fin S) * 769 + Nat.card (Fin U) * 769 +
    Nat.card (Fin S) * (Nat.card P.Ciphertext + 130) + Nat.card (Fin U) * (Nat.card P.Pk + 770) +
    Nat.card (Fin S) * 578) ?_ (by simp only [Nat.card_fin]; linarith)
  -- The watched queries.
  refine append_table empty (fun x s => Sum.elim (salt x s) (preKey x s)) given
    (fun x q (_ : Unit) => bit (∃ s, given s ∧ salt x s = q ∘ inl ∧ preKey x s = q ∘ inr)) 578
    (by count_bits) (fun s => hasV_append (hsalt s) (hpreKey s))
    (fun s isGiven => hasV_always fun _ => ⟨s, isGiven, rfl, rfl⟩) ?_ fun m₃ empty watched => ?_
  · exact fun x q other => funext fun _ => ite_eq_right fun ⟨s, isGiven, left, right⟩ =>
      other ⟨s, isGiven, by rw [left, right, Sum.elim_comp_inl_inr]⟩
  -- The users.
  refine append_table empty (fun _ => userName) (fun _ => True)
    (fun x name (o : Option (Fin 320 ⊕ P.Pk ⊕ Fin 320)) => o.elim (bit (∃ u, userName u = name))
      (Sum.elim (named userName (seed x) name)
        (Sum.elim (named userName (pk x) name) (named userName ζ name)))) _
    (by count_bits) (fun _ _ => .const _) (fun u _ => ?_) (fun x name other => ?_) fun m₄ empty users => ?_
  · simp only [named_of_name usersDistinct]
    exact hasV_prepend (.const _) (hasV_append (hseed u) (hasV_append (hpk u) fun _ => .const _))
  · simp only [named_of_unused _ other]
    funext o
    rcases o with _ | _ | _ | _
    exacts [ite_eq_right fun ⟨u, same⟩ => other ⟨u, trivial, same⟩, rfl, rfl, rfl]
  -- The challenges.
  refine append_table empty (fun x s => Sum.elim (userName (recipient s)) (ct x s)) (fun _ => True)
    (fun x (q : Fin 128 ⊕ P.Ciphertext → Bit) (_ : Unit) =>
      bit (∃ s, userName (recipient s) = q ∘ inl ∧ ct x s = q ∘ inr)) _
    (by count_bits) (fun s => hasV_append (fun _ => .const _) (hct s))
    (fun s _ => hasV_always fun _ => ⟨s, rfl, rfl⟩) ?_ fun m₅ empty challenges => ?_
  · exact fun x q other => funext fun _ => ite_eq_right fun ⟨s, left, right⟩ =>
      other ⟨s, trivial, by rw [left, right, Sum.elim_comp_inl_inr]⟩
  -- The answers to the three kinds of request.
  refine append_table empty (fun _ => userName) (fun _ => True) (fun x => answers x .corrupt) 769
    (by count_bits) (fun _ _ => .const _) (fun _ _ i => .const (named userName keySeeds _ i))
    (fun _ _ => named_of_unused _) fun m₆ empty corrupt => ?_
  refine append_table empty (fun _ => ctName) (fun _ => True) (fun x => answers x .reveal) 769
    (by count_bits) (fun _ _ => .const _) (fun s _ => hasV_paddedKey ctsDistinct hsent s)
    (fun _ _ other => by simp only [answers, answerRequest, named_of_unused _ other])
    fun m₇ empty reveal => ?_
  refine append_table empty (fun _ => ctName) (fun _ => True) (fun x => answers x .test) 769
    (by count_bits) (fun _ _ => .const _) (fun s _ => hasV_paddedKey ctsDistinct hshown s)
    (fun _ _ other => by simp only [answers, answerRequest, named_of_unused _ other])
    fun m₈ _ test => ?_
  -- No table has overwritten an earlier one.
  obtain ⟨test, same⟩ := test m₈ fun _ _ _ => rfl
  obtain ⟨reveal, same⟩ := reveal m₈ same
  obtain ⟨corrupt, same⟩ := corrupt m₈ same
  obtain ⟨challenges, same⟩ := challenges m₈ same
  obtain ⟨users, same⟩ := users m₈ same
  obtain ⟨watched, same⟩ := watched m₈ same
  refine next m₈ ⟨fixed.of_unchanged fun x _ => same x _ fun i above => by simp; omega, watched, users,
    challenges, fun k => ?_⟩ same
  cases k
  exacts [corrupt, reveal, test]

end ShannonKEM.Transform.Simulator

namespace ShannonKEM.Transform.Corruptions
open Classical Sum Cca Simulator
set_option maxRecDepth 20000

/-- **A program that only hashes can tell whether the attacker hashes the pre-key of a given ciphertext.**
Beyond her own cost, it pays the price of a decapsulation and a chain for each ciphertext, and one entry in
a table for each key and each fixed hash value. -/
theorem simulate_corrupting_attacker : SimulatorExists := by
  intro lm U S h h' c e d T X B I C _ _ P _ _ _ dig μ H W userName ctName recipient E fixedAt H₁ seed pk
    givenCt preKey ζ keySeeds given w givenKey fresh real short linear usersDistinct ctsDistinct
    hseed hpk hgivenCt hpreKey _ longPrice encryption digest price hT
  let H' (x) := replaceOn (fun q => ∃ i, fixedAt i = q) H₁ (H x)
  let coins (x s) := P.coins (H' x) (seed x (recipient s)) (w s)
  let ct (x s) := if given s then givenCt x s else
    P.encryptWith (H' x) (seed x (recipient s)) (pk x (recipient s)) (coins x s) (w s)
  -- Below, `y` holds each ciphertext after Relabel, and its digest.
  let final (x) (y : Fin S × (P.Ciphertext ⊕ Fin 448) → Bit) (s) : HashInput lm → Bit :=
    finalInput (first40 (coins x s 0)) ((ct x s ∘ inl) ∘ inl) fun i => y (s, inr i)
  let sent (x y s) : SharedKey := if given s then givenKey s else fun i => H' x (final x y s) ⟨i, by omega⟩
  let know (x y) : Knowledge P U S :=
    { userName, recipient, seed := seed x, pk := pk x, ζ, ct := ct x
      answers := answerRequest userName ctName keySeeds (sent x y) fun s =>
        if real then sent x y s else fresh s
      watched := fun q => ∃ s, given s ∧ (givenCt x s ∘ inl) ∘ inl = q ∘ inl ∧ preKey x s = q ∘ inr }
  let input (x) (y : Fin S × (P.Ciphertext ⊕ Fin 448) → Bit) : P.PublicData U S → Bit :=
    Sum.elim (fun (u, i) => Sum.elim (seed x u) (Sum.elim (pk x u) (ζ u)) i) fun (s, i) => y (s, inl i)
  have total : E.cost (h + 2 ^ 13) h' d +
      (S * (Nat.card P.Ciphertext + 2246) + U * (Nat.card P.Pk + 1539)) + Nat.card (Fin S) * (h + 4482) +
      (List.finRange S).length * e + Nat.card (Fin S) * (h + 4482 + P.chainLength * (h + 2 ^ 13)) +
      Nat.card (Fin S) * c + Nat.card I * 2306 ≤
      T + S * (d + P.chainLength * (h + 2 ^ 13)) + U * (Nat.card P.Pk + 2 ^ 11) + Nat.card I * 2306 := by
    have each : Nat.card P.Ciphertext + 2246 + 2 * (h + 4482) + e + c ≤ d := by omega
    rw [Nat.card_fin, List.length_finRange]
    linarith [Nat.mul_le_mul_left S each, U.zero_le]
  refine Attains.mono ?_ total
  -- Write down the fixed hash values.
  refine append_table (r := 2) (fun _ _ _ _ => rfl) (fun _ => fixedAt) (fun _ => True)
    (fun _ => fixedValues (fun q => ∃ i, fixedAt i = q) H₁) 2306 (by count_bits) (fun _ _ => .const _)
    (fun _ _ _ => .const _) (fun _ _ other => ite_eq_right fun ⟨i, same⟩ => other ⟨i, trivial, same⟩)
    fun m₁ empty written => ?_
  obtain ⟨fixed, same₁⟩ := written m₁ fun _ _ _ => rfl
  -- Make the ciphertexts that are not given, and their pre-keys.
  refine CanCompute.all (fun s V later => (canHash_through_table short fixed).encrypt encryption
    (seed := fun x => seed x (recipient s)) (pk := fun x => pk x (recipient s)) (w := fun _ => w s)
    (hseed.up later _) (hpk.up later _) fun _ => .const _) _ _ fun V₁ later₁ encrypted => ?_
  refine CanCompute.all (fun s V later => compute_preKey short fixed (seed := fun x => seed x (recipient s))
    (hseed.up (fun g => later (later₁ g)) _) (w s) P.chainLength) _ _ fun V₂ later₂ preKeys => ?_
  have hct : HasM V₂ ct := fun s =>
    hasV_later (hasV_either _ (hgivenCt.up later₁ s) fun i => encrypted (s, i)) later₂
  have since : Later W V₂ := fun g => later₂ (later₁ g)
  -- Relabel all ciphertexts and compute their digests.
  refine (supplies_all (List.finRange S) V₂ (fun _ _ _ => 0)
    (fun s V later => Supplies.relabel_and_digest linear longPrice digest false (seed := fun x => seed x (recipient s))
      (pk := fun x => pk x (recipient s)) (ct := fun x => ct x s) (hseed.up (fun g => later (since g)) _)
      (hpk.up (fun g => later (since g)) _) (hct.up later s)) (fun _ _ => .const 0) m₁ (fun _ _ _ => 0)
    (fun x G y => ind (False ∨ (know x y).Catches dig (H' x) G E (input x y) (fun _ => []) fun _ _ => 0)) _
    (holds_zeros fun x _ => same₁ x _ (by simp)) fun V₃ m₂ long y later₃ hy holds_long same₂ => ?_).congr
    fun x => avg_congr fun G => by simp only [List.mem_finRange, ite_true, _root_.false_or]; rfl
  -- Derive the shared keys.
  have fixed := fixed.of_unchanged (m' := m₂) fun x _ => same₂ x _ (by simp)
  refine CanCompute.all (fun s V later => hash_through_table short fixed (q := fun x => final x (y x) s)
    (has_last (fun _ => later (later₃ (preKeys (s, _)))) (fun _ => later (later₃ (hct s _)))
      fun i => later (hy (s, inr i)))) _ _ fun V later₄ derived => ?_
  have later : Later W V := fun g => later₄ (later₃ (since g))
  have hsent : HasM V fun x => sent x (y x) := fun s =>
    hasV_either _ (fun _ => .const _) fun _ => derived (s, _)
  -- Write the tables.
  refine write_tables fixed (fun x i u above => (same₂ x _ (by simp)).trans (empty x i u above))
    usersDistinct ctsDistinct recipient ζ keySeeds given (salt := fun x s => (givenCt x s ∘ inl) ∘ inl)
    (shown := fun x s => if real then sent x (y x) s else fresh s) (hseed.up later) (hpk.up later)
    (hct.up fun g => later₄ (later₃ g)) (fun s _ => later (hgivenCt s _)) (hpreKey.up later) hsent
    (fun s => hasV_either real (hsent s) fun _ => .const _) fun m₃ tables same₃ => ?_
  have blank (x) (a : List ℕ × List Bit) (notTable : ∀ i, 2 ≤ i → a.1 ≠ [i]) (notLong : a.1 ≠ []) :
      m₃ x a = [] :=
    (same₃ x a fun i above => notTable i (by omega)).trans ((same₂ x a notLong).trans (same₁ x a notTable))
  -- Run the attacker.
  refine run_from_tables (know := fun x => know x (y x)) (own := fun _ _ => []) (log := fun _ _ _ => 0)
    linear short longPrice encryption digest price E (s := fun x => input x (y x))
    (caught := fun _ => False) ?_ (.const _)
    { tables
      attacker x _ _ := blank x _ (fun i above => by simp; omega) (by simp)
      holds_long := holds_long.of_unchanged fun x _ => same₃ x _ (by simp)
      holds_log := ⟨_, holds_zeros fun x _ => blank x _ (fun i above => by simp; omega) (by simp),
        funext fun _ => readStored_empty.symm⟩ }
  rintro (⟨u, i | i | i⟩ | ⟨s, i⟩)
  exacts [later (hseed u i), later (hpk u i), .const (ζ u i), later₄ (hy (s, inl i))]

end ShannonKEM.Transform.Corruptions
