import ShannonKEM.ClassicalSecurity.Corruptions.KeyByKey
/-!
# Corruptions: from an eavesdropper on one key

The attacker tells shared keys from uniform strings only by querying the final hash of a ciphertext on
which she is tested. Unless two seeds collide or a decapsulation is simulated wrongly, she then finds a
pre-key of some recipient of a target (`pr_queriesTested_le`). `KeyByKey.lean` bounds the probability of
that for each recipient, and `corruptionSecure_of_one_key` adds up these bounds.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Corruptions
open Classical Sum Cca Scheme
attribute [local irreducible] avg
set_option exponentiation.threshold 1000
variable {lm n U S : ℕ} {B : Type} {P : Encryption lm}

/-- A bound on the probability that one of `m` queries leads to a wrong answer, when decapsulation is
simulated from the hash queries. Here `δ` bounds the failure probability, `θ` is about the reciprocal of
the length of the chain, and `T` is the attacker's cost. -/
def wrongAnswerRate (lm U : ℕ) (δ θ m T : ℚ) : ℚ :=
  m * (θ * (257 / 256 * δ + U / 2 ^ 312 + 2 ^ lm / 2 ^ 559)) + T * U / 2 ^ 448

/-! ## For fixed key seeds and messages -/

section
variable [P.RelabelPositions]

/-- The probability that the run is fair and she accepts. -/
def FixedDraws.acceptRate (X : FixedDraws P B n U S) (real : Prop) : ℚ :=
  avg fun Z => Pr fun H => X.Wins H real (keysOfBlocks Z)

/-- The probability that no key seeds collide and she finds the pre-key of a target of `u`. -/
def FixedDraws.findRate (X : FixedDraws P B n U S) (u : Fin U) (real : Prop) : ℚ :=
  avg fun Z => avg fun Y => Pr fun H =>
    (∀ u u', X.a u = X.a u' → u = u') ∧ X.FindsPreKey u H real (keysOfBlocks Z) (keysOfBlocks Y)

variable [Fintype P.Sk] {X : FixedDraws P B n U S} {δ θ m T : ℚ} (sizes : CountersFit P) (hn : n + 1 < 2 ^ 56)
  (message : 64 ≤ lm ∧ lm ≤ 320) (chain : (1 : ℚ) / P.chainLength + P.chainLength / 2 ^ 207 ≤ θ)
  (uniform : Unif X.φ) (failures : P.WorstKeyFailure U δ) (keyNames : ∀ u u', X.nu u = X.nu u' → u = u')
  (queries : MakesAtMost X.E m) (cost : m ≤ T)
include sizes hn message chain uniform failures keyNames queries cost

/-- If she queries the final hash of a tested ciphertext, then two seeds collide, or a decapsulation is
simulated wrongly, or she finds a pre-key of a recipient of a target. -/
theorem pr_queriesTested_le (distinct : ∀ u u', X.a u = X.a u' → u = u') (real : Prop) :
    (avg fun Z => Pr fun H => X.QueriesTestedKey H real (keysOfBlocks Z)) ≤
      (Nat.card Bytes40 : ℚ)⁻¹ * (U * U) + wrongAnswerRate lm U δ θ m T +
        ∑ u, ind (∃ s, X.can s ∧ X.dest s = u) * X.findRate u real := by
  have simulation (fresh) : _ ≤ wrongAnswerRate lm U δ θ m T :=
    pr_runs_differ_le (k := X.keySeed) (r := real) (fr := fresh) sizes hn message chain
      (le_trans (by positivity) chain) uniform failures keyNames distinct
      (fun H => by unfold FixedDraws.simulatedQueries FixedDraws.simulatedRun FixedDraws.queryTree attackerTree; dsimp only; apply queries) cost
  have three_ways (fresh) : (Pr fun H => X.QueriesTestedKey H real fresh) ≤
      (Nat.card Bytes40 : ℚ)⁻¹ * (U * U) + wrongAnswerRate lm U δ θ m T +
        ∑ u, ind (∃ s, X.can s ∧ X.dest s = u) * Pr fun H => X.QueriesTarget u H real fresh := by
    refine le_trans ?_ (add_le_add (add_le_add (pr_matrixSeeds_collide_le distinct) (simulation fresh)) le_rfl)
    simp only [Pr, ← avg_mul, ← avg_sum, ← avg_add, ← ind_and]
    refine avg_le fun H => le_trans (ind_or fun asks => ?_) (add_le_add (ind_or id) (ind_exists_le_sum _))
    refine or_iff_not_imp_left.2 fun good => ?_
    have distinctSeeds := of_not_not fun collision => good (.inl collision)
    exact exists_queriesTarget asks distinctSeeds
      (of_not_not fun wrong => good (.inr ⟨distinctSeeds, wrong⟩))
  refine (avg_le fun Z => three_ways (keysOfBlocks Z)).trans ?_
  rw [avg_add, avg_const, avg_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun u _ => ?_)
  simp only [avg_mul, FixedDraws.findRate, and_iff_right distinct]
  exact mul_le_mul_of_nonneg_left (avg_le fun Z => pr_queriesTarget_le sizes hn u) (ind_nonneg _)

/-- She accepts hardly more often in one case of the game than in the other, unless two key seeds or two
messages collide. -/
theorem acceptRate_le {real other : Prop} (opposite : other ↔ ¬ real) :
    X.acceptRate real ≤ X.acceptRate other +
      (ind (¬ ∀ u u', X.a u = X.a u' → u = u') + ind (¬ ∀ s s', X.w s = X.w s' → s = s') +
        ((S * S + U * U) / 2 ^ 320 + wrongAnswerRate lm U δ θ m T) +
        ∑ u, ind (∃ s, X.can s ∧ X.dest s = u) * X.findRate u real) := by
  by_cases collision : (¬ ∀ u u', X.a u = X.a u' → u = u') ∨ ¬ ∀ s s', X.w s = X.w s' → s = s'
  · -- After a collision the bound is at least 1.
    have rate (r) : 0 ≤ X.acceptRate r ∧ X.acceptRate r ≤ 1 :=
      avg_01 fun _ => avg_01 fun _ => ind_01 _
    have errors : 0 ≤ (S * S + U * U) / 2 ^ 320 + wrongAnswerRate lm U δ θ m T := by
      obtain ⟨D, nonneg, -, mean⟩ := failures
      have := (avg_nonneg nonneg).trans mean
      have : 0 ≤ θ := le_trans (by positivity) chain
      have := queries.nonneg
      have := queries.nonneg.trans cost
      unfold wrongAnswerRate
      positivity
    have found : 0 ≤ ∑ u, ind (∃ s, X.can s ∧ X.dest s = u) * X.findRate u real :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _)
        (avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _)
    have collides := (ind_pos trivial).symm.trans_le (ind_or fun _ => collision)
    linarith only [(rate real).2, (rate other).1, errors, found, collides]
  · obtain ⟨keySeeds, messages⟩ := not_or.1 collision
    have exchange : X.acceptRate real ≤ X.acceptRate other + _ := pr_wins_le_of_exchange (X := X) sizes hn opposite
    have inputs := pr_finalQueries_collide_le (X := X) (of_not_not messages)
    have asks := pr_queriesTested_le sizes hn message chain uniform failures keyNames queries cost
      (of_not_not keySeeds) real
    rw [show (Nat.card Bytes40 : ℚ) = 2 ^ 320 from cast_card_bits 320, inv_mul_eq_div] at inputs asks
    rw [ind_neg keySeeds, ind_neg messages]
    linarith only [exchange, inputs, asks]

end

/-! ## Adding up -/

section
omit [KeyLength]

/-- The random choices of the game, in the order that suits a single key. -/
theorem avg_reorder_choices {A B C D E Z Y H : Type} (f : A → B → C → D → E → Z → Y → H → ℚ) :
    (avg fun g => avg fun a => avg fun b => avg fun z => avg fun w => avg fun x => avg fun y =>
      avg fun h => f g a b z w x y h) =
    avg fun z => avg fun x => avg fun y => avg fun a => avg fun b => avg fun w => avg fun h =>
      avg fun g => f g a b z w x y h := by
  simp only [avg_comm (α := A)]
  simp only [avg_comm (β := Y)]
  simp only [avg_comm (β := Z)]
  simp only [avg_comm (β := D)]

/-- If each key contributes `γ`, and `β` for each of its targets, then `N` targets with `V` recipients
contribute `V γ + N β`. -/
theorem sum_over_recipients_le {dest : Fin S → Fin U} {can : Fin S → Prop} {V N : ℕ} {f : Fin U → ℚ}
    {γ β : ℚ} (recipients : Nat.card {u // ∃ s, can s ∧ dest s = u} ≤ V)
    (targets : Nat.card {s // can s} ≤ N) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (each_key : ∀ u, f u ≤ γ + Nat.card {s // can s ∧ dest s = u} * β) :
    ∑ u, ind (∃ s, can s ∧ dest s = u) * f u ≤ V * γ + N * β := by
  have partition : ∑ u, (Nat.card {s // can s ∧ dest s = u} : ℚ) = Nat.card {s // can s} := by
    simp only [cast_card_subtype]
    rw [Finset.sum_comm]
    exact Fintype.sum_congr _ _ fun s => by by_cases target : can s <;> simp [ind, target]
  calc _ ≤ ∑ u, (ind (∃ s, can s ∧ dest s = u) * γ + Nat.card {s // can s ∧ dest s = u} * β) := by
        refine Finset.sum_le_sum fun u _ =>
          (mul_le_mul_of_nonneg_left (each_key u) (ind_nonneg _)).trans ?_
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (ind_le_one _))
    _ ≤ V * γ + N * β := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, partition, ← cast_card_subtype]
        gcongr

/-- Strings of at least 320 bits rarely collide. -/
theorem pr_long_strings_collide_le {α : Type} [Fintype α] [Nonempty α] (k : ℕ) (embed : Bytes40 → α)
    (injective : ∀ x y, embed x = embed y → x = y) :
    (Pr fun x : Fin k → α => ¬ ∀ i j, x i = x j → i = j) ≤ k * k / 2 ^ 320 := by
  refine (Pr_collision_le (S := k) (φ := fun x : α => x) fun _ => rfl).trans ?_
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    ((cast_card_bits 320).symm.trans_le (cast_card_le embed injective))

end

/-- A query costs at least `h`, so an attacker of cost `T` makes at most `T / h` of them. -/
theorem PaysForQueries.makesAtMost {dig : LongHash B → P.Digest} {h h' c e d T : ℕ}
    {E : CorruptingAttacker lm B P.Ciphertext (P.PublicData U S)}
    (pays : PaysForQueries P dig E h h' c e d T) : MakesAtMost E (T / h) := by
  intro ρ H D A G relabel input answer x memory table
  have := pays.hash
  have := pays.decapsulation
  rw [le_div_iff₀' (Nat.cast_pos.2 (by omega))]
  exact_mod_cast (mul_numQueries_le_cost D (Nat.le_add_right ..) (by omega) E x memory table).trans pays.total

/-- **From one key to corruptions.** Suppose that an eavesdropper on one key and `k` ciphertexts has
advantage at most `α + β k` in the game for the pre-keys. Then an attacker with `N` possible targets for
`V` recipients has advantage at most `V α + N β`, plus terms for decryption failures, guesses and
collisions. -/
theorem corruptionSecure_of_one_key (simulator : SimulatorExists) : ReducesToOneKey := by
  intro lm n p P _ _ _ _ φ δ θ α β inRange uniform sizes hn message failures chain passive
    B _ dig U S V N nu ns dest can h h' c e d T E keyNames names recipients targets
    hash longHash encryption digest decapsulation total
  have : Fintype (pad P p).withLongTag.Sk := inferInstanceAs (Fintype P.Sk)
  have pays : PaysForQueries (pad P p).withLongTag dig E h h' c e d T :=
    ⟨hash, longHash, encryption, digest, decapsulation, total⟩
  dsimp only
  split
  case isFalse =>
    have rate (real) : (pad P p).withLongTag.corruptionGame dig φ nu ns dest can E real ∈ Set.Icc 0 1 := by
      iterate 7 refine avg_01 fun _ => ?_
      exact ind_01 _
    exact abs_sub_le_of_nonneg_of_le (rate _).1 (rate _).2 (rate _).1 (rate _).2
  obtain ⟨hα, hβ, passive⟩ := passive U S V N T h d hash ‹_›
  generalize α U S V N T h d = α at *
  generalize β U S V N T h d = β at *
  -- The bound for one key, with a list of its targets.
  have one_key (real u) : (avg fun G => avg fun a => avg fun b => avg fun z => avg fun w =>
      FixedDraws.findRate (P := (pad P p).withLongTag) ⟨φ, dig G, G, nu, ns, dest, can, E, a, b, z, w⟩ u real) ≤
      α + T / h * (1 + N * (N * N) / 2 ^ 256) / 2 ^ 320 + Nat.card {s // can s ∧ dest s = u} * β := by
    have list := (Finite.equivFin {s // can s ∧ dest s = u}).symm
    have among_targets : Nat.card {s // can s ∧ dest s = u} ≤ N := (Finite.card_le_of_embedding
      (Subtype.impEmbedding _ can fun _ => And.left)).trans targets
    have among_all : Nat.card {s // can s ∧ dest s = u} ≤ S :=
      (Finite.card_subtype_le _).trans (Nat.card_fin S).le
    generalize Nat.card {s // can s ∧ dest s = u} = k at *
    have rare := pr_findsPreKey_le simulator sizes hn message.2 keyNames names pays pays.makesAtMost
      (dest := dest) (can := can) (u := u) (ι := fun j => (list j).1)
      (fun _ _ same => list.injective (Subtype.ext same))
      (fun s => ⟨fun own => ⟨list.symm ⟨s, own⟩, by simp⟩, fun ⟨j, same⟩ => same ▸ (list j).2⟩)
      (passive k u.pos among_targets among_all)
    refine (avg_reorder_choices _).trans_le (le_trans (avg_le_const fun z => avg_le_const fun Z =>
      avg_le_const fun Y => rare z (keysOfBlocks Z) (keysOfBlocks Y) real) ?_)
    rw [add_right_comm, mul_comm β]
    gcongr
  -- Add these up, with the collisions of key seeds and of messages.
  suffices either : ∀ real other : Prop, (other ↔ ¬ real) →
      (pad P p).withLongTag.corruptionGame dig φ nu ns dest can E real -
        (pad P p).withLongTag.corruptionGame dig φ nu ns dest can E other ≤ _ from
    abs_sub_le_iff.2 ⟨either _ _ (by simp), either _ _ (by simp)⟩
  intro real other opposite
  rw [sub_le_iff_le_add', corruptionGame_eq_avg_wins dig φ keyNames, corruptionGame_eq_avg_wins dig φ keyNames]
  refine le_trans (avg_le fun G => avg_le fun a => avg_le fun b => avg_le fun z => avg_le fun w =>
    acceptRate_le (P := (pad P p).withLongTag) (X := ⟨φ, dig G, G, nu, ns, dest, can, E, a, b, z, w⟩)
      ⟨sizes.1, sizes.2, sizes.3⟩ hn message chain.1 uniform (failures U) keyNames pays.makesAtMost
      (div_le_self T.cast_nonneg (Nat.one_le_cast.2 (by omega))) opposite) ?_
  simp only [avg_add, avg_const, avg_sum, avg_mul]
  have keySeeds := pr_long_strings_collide_le U id fun _ _ => id
  have messages := pr_long_strings_collide_le S (zeroPad (lm := lm)) fun _ _ => zeroPad_inj message.1
  have found := sum_over_recipients_le recipients targets (by positivity) hβ (one_key real)
  refine add_le_add le_rfl
    (le_trans (add_le_add (add_le_add (add_le_add keySeeds messages) le_rfl) found) ?_)
  unfold wrongAnswerRate
  linear_combination (mul_self_nonneg (U : ℚ) + mul_self_nonneg (S : ℚ)) / 2 ^ 320

end ShannonKEM.Transform.Corruptions
