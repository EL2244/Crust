import ShannonKEM.ManyKeys.Subroutines
import ShannonKEM.ManyKeys.Views
/-!
# Corruptions that return the master seed

The paper's Lemma 18.18. In the general game a corruption returns only the key seed. An attacker for that
game has the master seeds built in, and runs the given one. When she hashes a master seed, it corrupts
its owner and so learns the block that she must see. Unlike the paper's simulator it keeps no list, and
it is always exact. But its run is not legitimate if she hashes the master seed of a tested recipient.
-/
noncomputable section
namespace ShannonKEM.KEM.ManyKeys
open Classical Sum Function Params Bridge
open Transform (Name named)
variable {P : Params} {U S h d : ℕ} (net : Network U S)

/-- The queries that the attacker makes. -/
def asked (E : P.NetworkAttacker U S h d) (w : World P U S) :=
  queriesOf (net.oracles w) E.steps (.start (uncurry w.user ⧺ uncurry w.ciphertext))

/-- She accepts in a legitimate run, and does not hash the master seed of a tested recipient. -/
def AcceptsWithoutGuessing (E : P.NetworkAttacker U S h d) (w : World P U S) : Prop :=
  net.Accepts E w ∧ ∀ s, ⟨.test, net.index s⟩ ∈ asked net E w →
    ⟨.hash, masterInput (w.masterSeed (net.recipient s))⟩ ∉ asked net E w

variable (s₀ : Seeds U) (nobody : Name)

/-- The index of the user whose master seed is hashed at `q`. -/
def owner (q : Bits P.HashInput) : Name :=
  extend (fun u => masterInput (s₀ u)) net.userIndex (fun _ => nobody) q

/-- The requests that the simulator makes to answer a query. -/
def requests : (Σ k, Bits ((P.networkQueries h d).Query k)) → List (Transform.Request × Name)
  | ⟨.hash, q⟩ => [(.corrupt, owner net s₀ nobody q)]
  | ⟨.decaps, _⟩ => []
  | ⟨.corrupt, q⟩ => [(.corrupt, q)]
  | ⟨.reveal, q⟩ => [(.reveal, q)]
  | ⟨.test, q⟩ => [(.test, q)]

variable {s₀ nobody}

theorem fair_iff (distinct : Injective s₀) (unused : ∀ u, net.userIndex u ≠ nobody)
    (l : List (Σ k, Bits ((P.networkQueries h d).Query k))) :
    Transform.Fair net.userIndex net.index net.recipient (· ∈ net.targets)
      (l.flatMap (requests net s₀ nobody)) ↔
    (∀ s, ⟨.test, net.index s⟩ ∈ l → s ∈ net.targets ∧ ⟨.reveal, net.index s⟩ ∉ l ∧
      ⟨.corrupt, net.userIndex (net.recipient s)⟩ ∉ l) ∧
    ∀ s, ⟨.test, net.index s⟩ ∈ l → ⟨.hash, masterInput (s₀ (net.recipient s))⟩ ∉ l := by
  have inputs : Injective fun u => P.masterInput (s₀ u) := masterInput_injective.comp distinct
  have owns (u) (q : Bits P.HashInput) : net.userIndex u = owner net s₀ nobody q ↔
      masterInput (s₀ u) = q := by
    by_cases listed : ∃ v, masterInput (s₀ v) = q
    · obtain ⟨v, rfl⟩ := listed
      rw [owner, inputs.extend_apply net.userIndex _ v, net.userIndex.injective.eq_iff]
      exact inputs.eq_iff.symm
    · rw [owner, extend_apply' _ _ _ listed]
      exact iff_of_false (unused u) fun same => listed ⟨u, same⟩
  have kinds (p : NetworkRequest → Prop) :
      (∃ k, p k) ↔ p .hash ∨ p .decaps ∨ p .corrupt ∨ p .reveal ∨ p .test :=
    ⟨fun ⟨k, hk⟩ => by cases k <;> simp [hk], by rintro (h | h | h | h | h) <;> exact ⟨_, h⟩⟩
  have mem (r) : r ∈ l.flatMap (requests net s₀ nobody) ↔
      (∃ q : Bits P.HashInput, ⟨.hash, q⟩ ∈ l ∧ r ∈ [(.corrupt, owner net s₀ nobody q)]) ∨
      (∃ q, ⟨.decaps, q⟩ ∈ l ∧ r ∈ []) ∨ (∃ q : Name, ⟨.corrupt, q⟩ ∈ l ∧ r ∈ [(.corrupt, q)]) ∨
      (∃ q : Name, ⟨.reveal, q⟩ ∈ l ∧ r ∈ [(.reveal, q)]) ∨
      ∃ q : Name, ⟨.test, q⟩ ∈ l ∧ r ∈ [(.test, q)] :=
    List.mem_flatMap.trans (Sigma.exists.trans (kinds _))
  rw [← forall_and]
  refine forall_congr' fun s => ?_
  rw [mem, mem, mem]
  simp only [List.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and, and_false, exists_false,
    List.not_mem_nil, true_and, owns, exists_eq_right', false_or, or_false, not_or]
  exact ⟨fun fair => ⟨fun t => ⟨(fair t).1, (fair t).2.1, (fair t).2.2.2⟩, fun t => (fair t).2.2.1⟩,
    fun ⟨fair, unguessed⟩ t => ⟨(fair t).1, (fair t).2.1, unguessed t, (fair t).2.2⟩⟩

theorem named_comp {I O O' : Type} (name : I → Name) (f : I → Bits O) (q : Name) (e : O' → O) :
    named name f q ∘ e = extend name (fun i => f i ∘ e) 0 q := by
  by_cases listed : ∃ i, name i = q
  · rw [named, dite_eq_left listed, extend_def, dite_eq_left listed]
  · rw [named, dite_eq_right listed, extend_apply' _ _ _ listed]; rfl

theorem Has.congr {Ω κ : Type} {K : Set (Ω → Bit)} {x y : Ω → Bits κ} (has : Has K x)
    (same : ∀ ω, x ω = y ω) : Has K y := funext same ▸ has

theorem Has.comp {Ω κ κ' : Type} {K : Set (Ω → Bit)} {x : Ω → Bits κ} (has : Has K x) (e : κ' → κ) :
    Has K fun ω => x ω ∘ e := fun i => has (e i)

theorem has_joined {Ω : Type} {K : Set (Ω → Bit)} {a b z : Ω → Seed} {rest : Ω → Bits (Fin 1088)}
    (ha : Has K a) (hb : Has K b) (hz : Has K z) (hrest : Has K rest) : Has K fun ω =>
      joined (U := 1) (fun _ => a ω) (fun _ => b ω) (fun _ => z ω) (fun _ => rest ω) 0 := fun i => by
  simp only [joined, bitAt]
  split_ifs <;> first | omega | apply ha | apply hb | apply hz | apply hrest

variable [Transform.KeyLength] (length : P.keyLength = keyBits)

/-- The oracles of the general game. -/
def surroundings (P : Params) (h h' d : ℕ) : Surroundings P.m (Layout P) (SchemeView P U S) where
  hash v := v.H
  decaps v name ct := named net.userIndex (v.oracle · ct) name
  request v := Transform.answerRequest net.userIndex net.index (fun u => v.a u ⧺ v.b u) v.sent v.shown
  h := h
  h' := h'
  d := d

/-- The simulator's tables. The first is addressed by hash inputs, and the others by users. -/
structure Tables (s₀ : Seeds U) (nobody : Name) (rest : Blocks U) (m : SchemeView P U S → Memory) :
    Prop where
  owner : Holds m [1, 0] fun _ => extend (fun u => P.masterInput (s₀ u)) (net.userIndex · - nobody) 0
  used : Holds (n := 1) m [1, 1] fun _ => extend net.userIndex (fun _ _ => 1) 0
  ζ : Holds m [1, 2] fun v => extend net.userIndex v.z 0
  rest : Holds m [1, 3] fun _ => extend net.userIndex rest 0
  seed : Holds m [1, 4] fun _ => extend net.userIndex s₀ 0

section
variable {net} {rest : Blocks U} {h' c : ℕ} {K : Set (SchemeView P U S → Bit)}
  {m : SchemeView P U S → Memory} {out : SchemeView P U S → Bit}
  {log : SchemeView P U S → List (Transform.Request × Name)}

theorem answer_hash (short : P.m ≤ 264) (distinct : Injective s₀) (unused : ∀ u, net.userIndex u ≠ nobody)
    (tables : Tables net s₀ nobody rest m) {q : SchemeView P U S → Bits P.HashInput} (hq : Has K q)
    (next : After (surroundings net P h h' d) (fun v => planted s₀ (joined v.a v.b v.z rest) v.H (q v))
      c K m out log) :
    Can (surroundings net P h h' d) (c + (h + 2 ^ 13)) K m out
      fun v => (.corrupt, owner net s₀ nobody (q v)) :: log v := by
  have inputs : Injective fun u => P.masterInput (s₀ u) := masterInput_injective.comp distinct
  refine Can.mono (c := c + 1088 + 1088 + 1088 + (Fintype.card (Fin 128) + 1088 + 1) +
    (Fintype.card (Fin 128) + 320 + 1) + (Fintype.card (Fin 128) + 1 + 1) + h + 2 ^ 10 + 128 +
    (Fintype.card P.HashInput + 128 + 1)) ?_ (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  -- Find the owner and corrupt her.
  refine Can.lookUp tables.owner hq fun K₁ m₁ shifted => ?_
  refine Can.gates (fun i x _ => x + nobody i) shifted shifted fun K₂ m₂ found => ?_
  replace found : Has K₂ fun v => owner net s₀ nobody (q v) := found.congr fun v => funext fun i => by
    by_cases listed : ∃ u, masterInput (s₀ u) = q v
    · obtain ⟨u, same⟩ := listed
      rw [← same, owner, inputs.extend_apply _ _ u, inputs.extend_apply _ _ u]
      exact sub_add_cancel ..
    · rw [owner, extend_apply' _ _ _ listed, extend_apply' _ _ _ listed]
      exact zero_add _
  refine Can.request .corrupt found fun K₃ m₃ keySeed => ?_
  -- Ask for the hash value, and look up the other parts of her block.
  refine Can.hash (((hq.mono m₁).mono m₂).mono m₃) fun K₄ m₄ value => ?_
  replace found := (found.mono m₃).mono m₄
  refine Can.lookUp tables.used found fun K₅ m₅ used => ?_
  refine Can.lookUp tables.ζ (found.mono m₅) fun K₆ m₆ ζ => ?_
  refine Can.lookUp tables.rest ((found.mono m₅).mono m₆) fun K₇ m₇ ending => ?_
  replace keySeed := (((keySeed.mono m₄).mono m₅).mono m₆).mono m₇
  replace value := ((value.mono m₅).mono m₆).mono m₇
  -- Return the block if there is an owner, and otherwise the hash value.
  refine Can.gates (fun _ x y => x - y)
    (has_joined (keySeed.comp inl) (keySeed.comp inr) (ζ.mono m₇) ending) value fun K₈ m₈ change => ?_
  refine Can.gates (fun _ x y => x * y) ((((used.mono m₆).mono m₇).mono m₈).comp fun _ => 0) change
    fun K₉ m₉ change => ?_
  refine Can.gates (fun _ x y => x + y) change ((value.mono m₈).mono m₉) fun K' m' answer => ?_
  refine next K' (fun _ h => m' (m₉ (m₈ (m₇ (m₆ (m₅ (m₄ (m₃ (m₂ (m₁ h))))))))))
    (answer.congr fun v => funext fun i => ?_)
  simp only [surroundings, Transform.answerRequest, named_comp, elim_comp_inl, elim_comp_inr,
    Function.comp_apply, planted, owner]
  by_cases listed : ∃ u, masterInput (s₀ u) = q v
  · obtain ⟨u, same⟩ := listed
    rw [← same, inputs.extend_apply _ _ u, inputs.extend_apply _ _ u]
    simp only [net.userIndex.injective.extend_apply, one_mul, sub_add_cancel]
    rfl
  · rw [extend_apply' _ _ _ listed, extend_apply' _ _ _ listed,
      extend_apply' _ _ nobody (not_exists.2 unused)]
    simp

/-- Where the answer to a request has the bits of a shared key. -/
theorem exists_keyPosition (length : P.keyLength = keyBits) :
    ∃ place : Fin P.keyLength → Transform.RequestAnswer, ∀ k : Transform.SharedKey,
      ((fun i : Fin 320 => bitAt k i) ⧺ fun i : Fin 320 => bitAt k (320 + i)) ∘ place =
        k ∘ Fin.cast length := by
  refine ⟨fun i => if low : i.1 < 320 then inl ⟨i, low⟩ else inr ⟨i - 320, by omega⟩,
    fun k => funext fun i => Eq.trans ?_ (bitAt_val k (Fin.cast length i))⟩
  by_cases low : i.1 < 320
  · simp only [Function.comp_apply, dite_eq_left low]; rfl
  · simp only [Function.comp_apply, dite_eq_right low, elim_inr, Nat.add_sub_cancel' (not_lt.1 low)]; rfl

theorem answer (short : P.m ≤ 264) (distinct : Injective s₀) (unused : ∀ u, net.userIndex u ≠ nobody)
    (tables : Tables net s₀ nobody rest m) (k : NetworkRequest)
    {q : SchemeView P U S → Bits ((P.networkQueries (h + 2 ^ 13) d).Query k)} (hq : Has K q)
    (next : After (surroundings net P h h' d) (fun v => net.oracles (h := h + 2 ^ 13) (d := d)
      (plant s₀ (joined v.a v.b v.z rest) (worldOf length v)) k (q v)) c K m out log) :
    Can (surroundings net P h h' d) (c + (P.networkQueries (h + 2 ^ 13) d).cost k) K m out
      fun v => requests net s₀ nobody ⟨k, q v⟩ ++ log v := by
  obtain ⟨place, key⟩ := exists_keyPosition length
  cases k with
  | hash => exact answer_hash short distinct unused tables hq next
  | decaps =>
    exact Can.decaps (hq.comp inl) ((hq.comp inr).comp position) fun K' more has =>
      next K' more ((has.comp (answerPosition length)).congr fun v => named_comp net.userIndex
        (v.oracle · ((q v ∘ inr) ∘ position)) (q v ∘ inl) (answerPosition length))
  | corrupt =>
    refine Can.mono (Can.request (log := log) .corrupt hq fun K₁ m₁ _ =>
      Can.lookUp tables.seed (hq.mono m₁) fun K₂ m₂ seed => next K₂ (m₁.trans m₂) seed) ?_
    change _ ≤ c + 2 ^ 13
    rw [Fintype.card_fin]
    omega
  | reveal =>
    exact Can.request (log := log) .reveal hq fun K' more has => next K' more <|
      (has.comp place).congr fun v => (named_comp ..).trans
        (congrArg (extend net.index · 0 (q v)) (funext fun s => key (v.sent s)))
  | test =>
    exact Can.request (log := log) .test hq fun K' more has => next K' more <|
      (has.comp place).congr fun v => (named_comp ..).trans
        (congrArg (extend net.index · 0 (q v)) (funext fun s => key (v.shown s)))

theorem fill_tables (short : P.m ≤ 264) (distinct : Injective s₀) (ζ : ∀ u, Has K fun v => v.z u)
    (next : ∀ K' m, K ⊆ K' → Tables net s₀ nobody rest m → (fun _ => 0) ∈ K' →
      (∀ v name a, m v (0 :: name, a) = []) → Can (surroundings net P h h' d) c K' m out log) :
    Can (surroundings net P h h' d) (c + 3 + U * 2 ^ 12) K (fun _ _ => []) out log := by
  refine Can.mono (c := c + U * (Fintype.card (Fin 128) + 384 + 1) +
    U * (Fintype.card (Fin 128) + 1088 + 1) + U * (Fintype.card (Fin 128) + 320 + 1) +
    U * (Fintype.card (Fin 128) + 1 + 1) + U * (Fintype.card P.HashInput + 128 + 1) + 1 +
    (([] : List Empty).length + 1 + 1)) ?_
    (by simp only [Fintype.card_sum, Fintype.card_fin, List.length_nil]; nlinarith)
  -- An empty memory gives the constant 0, and a gate the constant 1.
  refine Can.load [] ([] : List Empty) 1 (x := 0) nofun fun K₁ more zero => ?_
  refine Can.gate (fun _ _ => 1) (zero 0) (zero 0) ?_
  have constants (b : Bit) : (fun _ => b) ∈ insert (fun _ : SchemeView P U S => (1 : Bit)) K₁ := by
    obtain rfl | rfl := (by decide : ∀ b : Bit, b = 0 ∨ b = 1) b
    exacts [.inr (zero 0), .inl rfl]
  have users := net.userIndex.injective
  refine Can.table [1, 0] (key := fun u => P.masterInput (s₀ u)) (masterInput_injective.comp distinct)
    (value := fun _ u => net.userIndex u - nobody) constants (fun _ _ => constants _) (fun _ _ => rfl)
    fun _ t₀ o₀ => ?_
  refine Can.table [1, 1] users (value := fun _ _ _ => 1) constants (fun _ _ => constants _)
    (by simp [o₀]) fun _ t₁ o₁ => ?_
  refine Can.table [1, 2] users (value := fun v => v.z) constants (fun u i => .inr (more (ζ u i)))
    (by simp [o₀, o₁]) fun _ t₂ o₂ => ?_
  refine Can.table [1, 3] users (value := fun _ => rest) constants (fun _ _ => constants _)
    (by simp [o₀, o₁, o₂]) fun _ t₃ o₃ => ?_
  refine Can.table [1, 4] users (value := fun _ => s₀) constants (fun _ _ => constants _)
    (by simp [o₀, o₁, o₂, o₃]) fun m t₄ o₄ => ?_
  exact next _ m (fun _ h => .inr (more h)) ⟨t₀.congr (by simp [o₁, o₂, o₃, o₄]),
    t₁.congr (by simp [o₂, o₃, o₄]), t₂.congr (by simp [o₃, o₄]), t₃.congr (by simp [o₄]), t₄⟩
    (constants 0) (by simp [o₀, o₁, o₂, o₃, o₄])

end

/-- **The simulator.** -/
theorem exists_simulator (short : P.m ≤ 264) (distinct : Injective s₀) (few : U < 2 ^ 128)
    (E : P.NetworkAttacker U S (h + 2 ^ 13) d) (rest : Blocks U) (h' : ℕ) :
    ∃ M : Transform.CorruptingAttacker P.m Empty (Layout P) _,
      M.cost h h' d ≤ E.cost + 3 + U * 2 ^ 12 ∧ ∀ (v : SchemeView P U S) long,
      (v.run net.userIndex net.index M long).1 = 1 ∧ Transform.Fair net.userIndex net.index
        net.recipient (· ∈ net.targets) (v.run net.userIndex net.index M long).2 ↔
      AcceptsWithoutGuessing net E (plant s₀ (joined v.a v.b v.z rest) (worldOf length v)) := by
  obtain ⟨nobody, unused⟩ : ∃ nobody, ∀ u, net.userIndex u ≠ nobody := by
    by_contra! onto
    have := Nat.card_le_card_of_surjective net.userIndex onto
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin] at this
    exact few.not_ge this
  let w (v : SchemeView P U S) := plant s₀ (joined v.a v.b v.z rest) (worldOf length v)
  let input v := uncurry (w v).user ⧺ uncurry (w v).ciphertext
  have can : Can (surroundings net P h h' d) (E.cost + 3 + U * 2 ^ 12)
      (Set.range fun i (v : SchemeView P U S) => v.publicData i) (fun _ _ => [])
      (fun v => E.run (net.oracles (w v)) (input v) ())
      fun v => (asked net E (w v)).flatMap (requests net s₀ nobody) := by
    refine fill_tables (rest := rest) (nobody := nobody) short distinct
      (fun u i => ⟨inl (u, inr (inr i)), rfl⟩) fun K m more tables zero empty => ?_
    refine Can.program (fun v => net.oracles (w v)) m (requests net s₀ nobody)
      (fun k _ m' _ _ _ _ same => answer length short distinct unused
        ⟨tables.owner.congr (same 0), tables.used.congr (same 1), tables.ζ.congr (same 2),
          tables.rest.congr (same 3), tables.seed.congr (same 4)⟩ k)
      (E.output ()) E.steps (fun v => .start (input v)) ?_ empty fun _ _ _ => rfl
    rintro ((⟨u, (i | i) | i⟩ | ⟨s, i⟩) | _)
    exacts [more ⟨inl (u, inl i), rfl⟩, more ⟨inl (u, inr (inl i)), rfl⟩,
      more ⟨inl (u, inr (inr i)), rfl⟩, more ⟨inr (s, layout i), rfl⟩, zero]
  obtain ⟨M, cost, run⟩ := can _ (·.publicData) subset_rfl
  refine ⟨M, cost, fun v long => ?_⟩
  rw [show v.run net.userIndex net.index M long = _ from run v long]
  exact (and_congr_right' (fair_iff net distinct unused (asked net E (w v)))).trans and_assoc.symm

end ShannonKEM.KEM.ManyKeys
