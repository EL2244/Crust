import ConstantNoise.Simulation.Planting

/-!
# Both games agree with the intermediate game

They give the same answers until the attacker asks for the end of a chain of a challenge, or a bad event occurs.
-/

noncomputable section
namespace ConstantNoise
open Function Classical
variable {U c : ℕ} {H G : Hash} {decaps : Hash → SecretKey → Ciphertext → Option SharedKey} {ct : Ciphertext}
  {key : SharedKey} {m : Message}

/-- The parts of a ciphertext that Enc has made. -/
theorem of_encryptWith {M : KeyMatrix} {h : Str 256} {salt : Salt} (e : encryptWith H M h salt m = some (ct, key)) :
    ct.1 = salt ∧ ct.2.1 = tag H (messageInput h salt m) ∧ ct.2.2.1 = (slowParts H (messageInput h salt m)).1 ∧
      compressedBody M m (randomness H (slowParts H (messageInput h salt m)).1 (slowParts H (messageInput h salt m)).2.2.1) =
        some ct.2.2.2.2 := by
  simp only [encryptWith, Option.map_eq_some_iff, Header.attach, headerOf, Prod.mk.injEq] at e
  obtain ⟨y, body, rfl, -⟩ := e
  exact ⟨rfl, rfl, rfl, body⟩

theorem reencrypt_eq_some {sk : SecretKey} :
    reencrypt H sk ct m = some key ↔ encrypt H (publicKey H sk) ct.1 m = some (ct, key) := by
  rw [reencrypt]
  generalize encrypt H (publicKey H sk) ct.1 m = result
  rcases result with _ | ⟨ct', key'⟩ <;> simp

theorem Books.lookup_eq_some {b : Books} {h : Str 256} : b.lookup h ct = some key ↔ b.2.2 (h, ct.1, ct.2.1) = some (ct, key) := by
  rw [lookup]
  generalize b.2.2 (h, ct.1, ct.2.1) = entry
  rcases entry with _ | ⟨ct', key'⟩ <;> simp

theorem Setup.matrixOf_hash (setup : Setup U c) (inj : Injective setup.hash) (ν : Fin U) :
    setup.matrixOf (setup.hash ν) = setup.matrix ν := by
  have mem := mem_listOf ν
  rw [matrixOf]
  generalize listOf (Fin U) = l at mem
  induction l with
  | nil => cases mem
  | cons ν' l ih =>
    by_cases e : ν = ν'
    · rw [e, List.foldr_cons, update_self]
    · rw [List.foldr_cons, update_of_ne (inj.ne e), ih ((List.mem_cons.1 mem).resolve_left e)]

/-! ## The scheme under the planted oracle -/

namespace World.Planted
variable {W : World U c} {s : Hidden U c} {K : Fin U × Fin c → SharedKey} (planted : W.Planted s K G)
include planted

theorem public_differs : G.DiffersOnly W.H (¬ ·.IsPublic) := planted.differs.mono fun u changed => by
  rcases changed with secret | ⟨t, i, rfl⟩
  · cases u <;> first | exact id | exact fun _ => secret
  · exact id

theorem secretSets_eq (ν : Fin U) : secretSets G (s.sk ν) = W.x ν := by
  simp only [ConstantNoise.secretSets_eq, planted.seeds, planted.sets]

theorem publicKey_eq (ν : Fin U) : publicKey G (s.sk ν) = W.pk ν := by
  unfold World.pk idealKey idealMatrix withSyndromes back
  simp only [publicKey, planted.secretSets_eq, planted.seeds, Fin.append_right,
    planted.public_differs.matrixA (seedA := W.seedA ν) fun _ no => no trivial]

theorem keyHash_eq (ν : Fin U) : keyHash G (W.pk ν) = W.h ν := planted.public_differs.keyHash fun no => no trivial

theorem encrypt_eq (ν : Fin U) (salt : Salt) (m : Message) :
    encrypt G (W.pk ν) salt m = encryptWith G (W.M ν) (W.h ν) salt m := by
  rw [ConstantNoise.encrypt_eq, planted.keyHash_eq]
  unfold matrixM World.pk World.M idealKey idealMatrix withSyndromes back
  simp only [Fin.append_right, planted.public_differs.matrixA (seedA := W.seedA ν) fun _ no => no trivial]

theorem randomness_challenge (t : Fin U × Fin c) : randomness G (W.header t).r₀ (s.rnd t) = W.ρ t := by
  have code (r₀) := planted.public_differs.innerCode (r₀ := r₀) fun _ _ no => no trivial
  have string (σ) := planted.public_differs.publicString (σ := σ) (fun _ no => no trivial) fun _ no => no trivial
  simp only [randomness, World.ρ, code, string, planted.secrets t, planted.coins t]

theorem encrypt_challenge (t : Fin U × Fin c) :
    encryptWith G (W.M t.1) (W.h t.1) (W.header t).salt (W.message t) = (W.challenge t).map fun e => (e.1, K t) := by
  rw [encryptWith, ← World.ξ, planted.slow, planted.tag, World.challenge, Option.map_map]
  simp only [planted.randomness_challenge]
  rfl

/-- Encaps gives the challenges of the intermediate game. -/
theorem encaps_eq (t : Fin U × Fin c) : encaps G (W.pk t.1) (s.z t) = (W.challenge t).map fun e => (e.1, K t) := by
  have derived := planted.message t
  rw [← planted.keyHash_eq] at derived
  rw [ConstantNoise.encaps_eq G _ _ derived, planted.encrypt_eq, ← planted.encrypt_challenge, World.message]

/-- Tag and Slow are changed only at the inputs of the challenges. -/
theorem other_input {ξ : Str 704} (other : ∀ t, W.ξ t ≠ ξ) :
    ConstantNoise.tag G ξ = ConstantNoise.tag W.H ξ ∧ slowParts G ξ = slowParts W.H ξ := by
  have ends (i) : chainEnd G ξ i = chainEnd W.H ξ i := planted.differs.chainEnd fun x changed same => by
    obtain ⟨t, i, e⟩ := changed.resolve_left id
    exact other t ((congrArg Prod.fst (Use.chain.inj e)).symm.trans (congrArg Prod.fst same))
  simp only [ConstantNoise.tag, slowParts, ConstantNoise.slow, ends, and_self]

/-- If there is no failure and no other message has the same tag, then Decaps returns the sender's key. -/
theorem decaps_eq (isDecaps : IsDecaps decaps) {ν : Fin U} (e : encryptWith G (W.M ν) (W.h ν) ct.1 m = some (ct, key))
    (works : ¬ Fails (W.x ν) (W.M ν) m
      (randomness G (slowParts G (messageInput (W.h ν) ct.1 m)).1 (slowParts G (messageInput (W.h ν) ct.1 m)).2.2.1))
    (unique : ∀ m', ConstantNoise.tag G (messageInput (W.h ν) ct.1 m') = ct.2.1 → m' = m) :
    decaps G (s.sk ν) ct = some key := by
  obtain ⟨-, τ, r₀, body⟩ := of_encryptWith e
  have only (m') : m' ∈ matching G (s.sk ν) ct ↔ m' = m := by
    obtain ⟨y, body', candidate⟩ := not_not.1 works
    rw [← Option.some.inj (body.symm.trans body'), ← r₀] at candidate
    simp only [matching, Set.mem_ofPred_eq, planted.secretSets_eq, planted.publicKey_eq, planted.keyHash_eq]
    exact ⟨fun h => unique m' h.2, fun same => by rw [same]; exact ⟨candidate, τ.symm⟩⟩
  rcases isDecaps G (s.sk ν) ct with ⟨m', mem, result⟩ | ⟨-, no⟩
  · rwa [result, (only m').1 mem, reencrypt_eq_some, planted.publicKey_eq, planted.encrypt_eq]
  · exact absurd ⟨m, (only m).2 rfl, fun m' => (only m').1⟩ no

end World.Planted

/-! ## The answers -/

/-- What can make the games differ. -/
inductive World.Trouble (W : World U c) (s : Hidden U c) (history : List Query) : Prop
  | ask (h : W.Ask history)
  | bad (h : W.Bad history)
  | guess (h : ∃ q ∈ history, s.GuessedBy W.H q)

variable {W : World U c} {s : Hidden U c} {K : Fin U × Fin c → SharedKey} {earlier history : List Query} {q : Query} {ν : Fin U}

/-- A query for a changed end completes its chain, comes after its completion, or is early. -/
theorem World.Trouble.of_end {t : Fin U × Fin c} {i : Fin 9} (asked : Asked W.H (W.ξ t, i) (lastStep i) history) :
    W.Trouble s history := by
  by_cases early : Early W.H history
  · exact .bad (.early early)
  · exact .ask ⟨t, i, complete_of_asked _ early asked⟩

theorem World.Trouble.later (earlier history : List Query) (suffix : earlier <:+ history) :
    W.Trouble s earlier → W.Trouble s history
  | .ask ⟨t, i, done⟩ => .of_end (t := t) ((asked_of_complete done (lastStep_lt i)).later suffix)
  | .bad h => .bad (h.later suffix)
  | .guess ⟨q, mem, h⟩ => .guess ⟨q, suffix.subset mem, h⟩

theorem World.asked_end {ξ : Str 704} (done : (W.books earlier).Evaluated ξ) (i : Fin 9) :
    Asked W.H (ξ, i) (lastStep i) (q :: earlier) :=
  (asked_of_complete (done i) (lastStep_lt i)).later (List.suffix_cons _ _)

/-- By (f), an evaluated input has a tag of its own. -/
theorem World.own_tag (calm : ¬ W.Trouble s (q :: earlier)) {h : Str 256} {salt : Salt}
    (done : (W.books earlier).Evaluated (messageInput h salt m)) : ¬ W.SharesTag h salt m :=
  fun shares => calm (.bad (.tagCollision ⟨_, _, _, W.asked_end done 8, shares⟩))

namespace World.Planted
variable (planted : W.Planted s K G)
include planted

/-- An evaluated input is not that of a challenge, and by (b) its encryption uses no hash block that was changed. -/
theorem evaluated_input (calm : ¬ W.Trouble s (q :: earlier)) {ξ : Str 704} (done : (W.books earlier).Evaluated ξ) :
    ConstantNoise.tag G ξ = ConstantNoise.tag W.H ξ ∧ slowParts G ξ = slowParts W.H ξ ∧
      ∀ r₀, randomness G r₀ (slowParts W.H ξ).2.2.1 = randomness W.H r₀ (slowParts W.H ξ).2.2.1 := by
  have asked := W.asked_end (q := q) done 0
  obtain ⟨tag, slow⟩ := planted.other_input (ξ := ξ) fun t e => calm (.of_end (t := t) (i := 0) (by rwa [e]))
  refine ⟨tag, slow, fun r₀ => planted.differs.randomness fun u used changed => ?_⟩
  obtain ⟨p, mem, step⟩ := asked
  rcases changed with secret | ⟨t, i, rfl⟩
  · cases u with
    | secret | coin => exact calm (.guess ⟨p, mem, .inr ⟨_, step, secret.imp fun t e => e.trans used.2⟩⟩)
    | band | offset | code => exact secret
    | _ => exact used
  · exact used

theorem evaluated_encryption (calm : ¬ W.Trouble s (q :: earlier)) {M : KeyMatrix} {h : Str 256} {salt : Salt}
    (done : (W.books earlier).Evaluated (messageInput h salt m)) : encryptWith G M h salt m = encryptWith W.H M h salt m := by
  simp only [encryptWith, planted.evaluated_input calm done]

/-- **Suppose that the query is the encryption of an evaluated input.** By (g) its message is a candidate, and by (f) no other
candidate has its tag. So Decaps returns its key. -/
theorem decaps_of_evaluated (isDecaps : IsDecaps decaps) (calm : ¬ W.Trouble s (q :: earlier))
    (done : (W.books earlier).Evaluated (messageInput (W.h ν) ct.1 m))
    (e : encryptWith W.H (W.M ν) (W.h ν) ct.1 m = some (ct, key)) : decaps G (s.sk ν) ct = some key := by
  obtain ⟨-, τ, -⟩ := of_encryptWith e
  obtain ⟨-, slow, blocks⟩ := planted.evaluated_input calm done
  refine planted.decaps_eq isDecaps ((planted.evaluated_encryption calm done).trans e) ?works fun m' τ' => ?unique
  case works =>
    rw [slow, blocks]
    exact fun fails => calm (.bad (.failure ⟨ν, _, m, fun i => W.asked_end done _, fails⟩))
  case unique =>
    refine not_not.1 fun ne => W.own_tag calm done ?_
    by_cases challenge : ∃ t, W.ξ t = messageInput (W.h ν) ct.1 m'
    · obtain ⟨t, input⟩ := challenge
      exact .inl ⟨t, by rw [← τ, ← τ', ← input, planted.tag]⟩
    · exact .inr ⟨m', ne, by rw [← τ, ← τ', (planted.other_input (not_exists.1 challenge)).1]⟩

/-- **Suppose that Decaps accepts the query.** Then it is the encryption of some message input. By (c) this is not the input of
a challenge, and by (e) it is evaluated. -/
theorem evaluated_of_decaps (isDecaps : IsDecaps decaps) (calm : ¬ W.Trouble s (.decaps ν ct :: earlier))
    (accepted : decaps G (s.sk ν) ct = some key) (allowed : ¬ W.Received ν ct earlier) :
    ∃ m, (W.books earlier).Evaluated (messageInput (W.h ν) ct.1 m) ∧ encryptWith W.H (W.M ν) (W.h ν) ct.1 m = some (ct, key) := by
  have good : ¬ W.Bad (.decaps ν ct :: earlier) := fun bad => calm (.bad bad)
  obtain ⟨m, -, e⟩ := (isDecaps G (s.sk ν) ct).resolve_right fun h => nomatch accepted.symm.trans h.1
  rw [e, reencrypt_eq_some, planted.publicKey_eq, planted.encrypt_eq] at accepted
  have other (t) : W.ξ t ≠ messageInput (W.h ν) ct.1 m := fun e => by
    obtain ⟨h, salt, message⟩ := messageInput_inj.1 e
    obtain rfl := not_not.1 (mt Bad.sameHash good) h
    rw [← salt, ← message, planted.encrypt_challenge, Option.map_eq_some_iff] at accepted
    obtain ⟨⟨ct', key'⟩, challenge, e⟩ := accepted
    obtain rfl : ct' = ct := congrArg Prod.fst e
    exact good (.premature ⟨t, Happens.now ⟨fun ⟨q, mem, e⟩ => allowed ⟨t.2, key', e ▸ mem, challenge⟩, _, _, rfl, salt.symm⟩⟩)
  obtain ⟨-, τ, r₀, -⟩ := of_encryptWith accepted
  rw [(planted.other_input other).1] at τ
  rw [(planted.other_input other).2] at r₀
  have done : (W.books earlier).Evaluated (messageInput (W.h ν) ct.1 m) := fun i =>
    complete_of_asked _ (fun early => good (.early (early.later (List.suffix_cons _ _))))
      (not_not.1 fun unseen => good (.forged ⟨ν, ct, m, i, Happens.now ⟨unseen, rfl⟩, τ.symm, r₀.symm⟩))
  exact ⟨m, done, (planted.evaluated_encryption calm done).symm.trans accepted⟩

end World.Planted

/-- The table holds exactly the encryptions of the evaluated inputs, because by (f) no two of them share an entry. -/
theorem World.lookup_iff (calm : ¬ W.Trouble s (q :: earlier)) : (W.books earlier).lookup (W.h ν) ct = some key ↔
    ∃ m, (W.books earlier).Evaluated (messageInput (W.h ν) ct.1 m) ∧ encryptWith W.H (W.M ν) (W.h ν) ct.1 m = some (ct, key) := by
  have stores := booksAfter_stores W.H W.setup.matrixOf earlier (W.h ν) ct.1 ct.2.1
  have distinct : Injective W.h := not_not.1 fun same => calm (.bad (.sameHash same))
  rw [show W.setup.matrixOf (W.h ν) = W.M ν from W.setup.matrixOf_hash distinct ν] at stores
  rw [Books.lookup_eq_some]
  constructor
  · intro stored
    obtain ⟨m, done, -, e⟩ := stores.resolve_left fun h => Option.some_ne_none _ (stored.symm.trans h.1)
    exact ⟨m, done, e.symm.trans stored⟩
  · rintro ⟨m, done, e⟩
    obtain ⟨-, τ, -⟩ := of_encryptWith e
    obtain ⟨m', -, τ', stored⟩ := stores.resolve_left fun h => h.2 m done τ.symm
    obtain rfl : m' = m := not_not.1 fun ne => W.own_tag calm done (.inr ⟨m', ne, τ.symm.trans τ'.symm⟩)
    exact stored.trans e

/-- The table accepts a query exactly if Decaps does and the query is not a challenge that has been handed over. -/
theorem World.Planted.lookup_iff_decaps (planted : W.Planted s K G) (isDecaps : IsDecaps decaps)
    (calm : ¬ W.Trouble s (.decaps ν ct :: earlier)) :
    (W.books earlier).lookup (W.h ν) ct = some key ↔ decaps G (s.sk ν) ct = some key ∧ ¬ W.Received ν ct earlier := by
  rw [W.lookup_iff calm]
  refine ⟨fun ⟨m, done, e⟩ => ⟨planted.decaps_of_evaluated isDecaps calm done e, ?_⟩,
    fun ⟨accepted, allowed⟩ => planted.evaluated_of_decaps isDecaps calm accepted allowed⟩
  rintro ⟨t, key', -, challenge⟩
  obtain ⟨-, τ, -⟩ := of_encryptWith e
  obtain ⟨y, -, same⟩ := Option.map_eq_some_iff.1 challenge
  exact W.own_tag calm done (.inl ⟨(ν, t), τ.symm.trans (congrArg (·.1.2.1) same).symm⟩)

/-- **The real and the random game give the answers of the intermediate game**, until there is trouble. -/
theorem World.Planted.answer_eq (planted : W.Planted s K G) (isDecaps : IsDecaps decaps) (earlier : List Query) (q : Query)
    (calm : ¬ W.Trouble s (q :: earlier)) :
    answer G (fun ν => decaps G (s.sk ν)) (fun ν t => W.challenge (ν, t)) earlier q = simulatedAnswer W.H W.setup earlier q := by
  cases q with
  | challenge ν t => simp only [answer, simulatedAnswer, World.setup]
  | hash f x j =>
    refine planted.differs.block (fun u changed hf hx => ?_) fun y form changed => ?_
    · rcases changed with secret | ⟨t, i, e⟩
      · exact absurd (.guess ⟨_, List.mem_cons_self, .inl ⟨u, ⟨j, by rw [hf, hx]⟩, secret⟩⟩) calm
      · exact ⟨_, e⟩
    · obtain ⟨t, i, e⟩ := changed.resolve_left id
      exact calm (.of_end (t := t) (i := i) ⟨_, List.mem_cons_self, form.trans (congrArg some (Use.chain.inj e))⟩)
  | decaps ν ct =>
    simp only [answer, simulatedAnswer]
    refine dite_congr rfl (fun h => ?_) fun _ => rfl
    have iff (key) := planted.lookup_iff_decaps isDecaps (ν := ⟨ν, h⟩) (key := key) calm
    split_ifs with received
    · exact (congrArg flagged (Option.eq_none_iff_forall_ne_some.2 fun key e => ((iff key).1 e).2 received)).symm
    · exact congrArg flagged (Option.ext fun key => ((iff key).trans (and_iff_left received)).symm)

end ConstantNoise
