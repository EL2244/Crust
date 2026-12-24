import ShannonKEM.Quantum.Chain.TotalLoad
import ShannonKEM.Quantum.Games.Views
import ShannonKEM.Quantum.Planting.Symmetry
/-!
# Detaching a challenge from its message

In the *detached* game, challenge `n` is a ciphertext that fits every slot, but no point has the stream
that encrypts to it. Its shared key is uniform and its pre-key is never flagged. The planted game results
by giving one point that stream, and changing the oracles where the pre-key is used. This is a
replacement in the sense of the lemma on the chain.
-/
noncomputable section
namespace ShannonKEM.KEM.Planting
open Classical Sum Function Params Chain Reprogramming
variable {L : QuantumLevel} {S m : ℕ} {r : Resources} (X : L.params.Implementation) (n : Fin S)

/-- Each flag is a function of two facts about a query: whether it uses the pre-key of challenge `n`,
and whether it uses that of another challenge. -/
abbrev FlagRule (m : ℕ) : Type := Fin m → Prop → Prop → Prop

/-- The rule that overlooks challenge `n`. -/
def FlagRule.blind (φ : FlagRule m) : FlagRule m := fun i _ other => φ i False other

variable (φ : FlagRule m) (real : Bool)

def flaggedBy (st : L.params.Stage S) (final : L.params.Hash) : (L.queries.flagged m).Oracles :=
  withFlags (st.oracles X final) fun i k q =>
    φ i (st.usesPreKey X n k q) (∃ s, s ≠ n ∧ st.usesPreKey X s k q)

theorem flaggedBy_eq {st₀ st₁ : L.params.Stage S} {final₀ final₁ k q}
    (answer : st₀.oracles X final₀ k q = st₁.oracles X final₁ k q) (unused : ¬ st₁.usesPreKey X n k q)
    (others : ∀ s, s ≠ n → (st₀.usesPreKey X s k q ↔ st₁.usesPreKey X s k q)) :
    flaggedBy X n φ.blind st₀ final₀ k q = flaggedBy X n φ st₁ final₁ k q := by
  have same (i) : φ.blind i (st₀.usesPreKey X n k q) (∃ s, s ≠ n ∧ st₀.usesPreKey X s k q) =
      φ i (st₁.usesPreKey X n k q) (∃ s, s ≠ n ∧ st₁.usesPreKey X s k q) :=
    congrArg₂ (φ i) (eq_false unused).symm (propext (exists_congr fun s => and_congr_right (others s)))
  simp only [flaggedBy, withFlags, answer, same]

theorem derive_eq {final final' : L.params.Hash} {K key : Seed}
    (same : ∀ q, seedOf q ≠ K → final' q = final q) (ne : key ≠ K) (pk ct) :
    X.derive final' pk key ct = X.derive final pk key ct := by
  simp only [Implementation.derive]
  rw [same _ (by rwa [seedOf_hashInput])]

/-- The pre-key with which a query evaluates the final hash function, if the point `x` is skipped. -/
def keyRead (st : L.params.Stage S) (x : L.params.Point) : ∀ k, Bits (L.queries.Query k) → Seed
  | .hash, q => seedOf (P := L.params) q
  | .decaps, ct => (Stage.accepted X { st with recover := recoverExcept x st.hash st.pk } ct).getD st.ζ

variable (pk : L.params.PublicKey) (ζ : Seed) (xs : Fin S → L.params.Point) (σ : Shape L.params)

/-- The stage with the hash function `G` on which challenge `n` has the shape `σ` and the pre-key `K`. -/
def stageWith (K : Seed) (G : L.params.Hash) : L.params.Stage S :=
  ⟨G, pk, ζ, fun s => if s = n then σ.ciphertext (xs n ∘ inl) else encrypt G pk (xs s),
    fun s => if s = n then K else preKey G pk (xs s), recoverBySearch G pk⟩

/-- What a program is given in the detached game. -/
def detached (final : L.params.Hash) (random : Fin S → Bits (Fin L.params.keyLength))
    (H : L.params.Hash) : (L.queries.flagged m).Oracles × Bits (L.params.Challenge S) :=
  let st := stageWith n pk ζ xs σ 0 (σ.hash pk H)
  (flaggedBy X n φ st final, st.input X fun s =>
    if s ≠ n ∧ real then X.derive final pk (st.preKey s) (st.challenge s) else random s)

variable {x : L.params.Point} {H H' : L.params.Hash}

theorem Shape.hash_eq (h : SameOff x H H') {q} (eq : H' q = H q) : σ.hash pk H' q = σ.hash pk H q := by
  simp only [Shape.hash, fitSlots, addToSlots, addToRows, row_congr (h.agree 1), mask_congr (h.agree 2),
    extendedMatrix_congr (h.agree 1), eq]

theorem Shape.sameOff (h : SameOff x H H') : SameOff x (σ.hash pk H) (σ.hash pk H') :=
  fun q hq => (σ.hash_eq pk h (h q hq).symm).symm

theorem simulatedStage_opened (size : Sizes L.params) (μ K) :
    simulatedStage (σ.opened pk (xs n ∘ inl ⧺ μ) K (σ.hash pk H)) pk ζ (update xs n (xs n ∘ inl ⧺ μ)) =
      stageWith n pk ζ xs σ K (σ.opened pk (xs n ∘ inl ⧺ μ) K (σ.hash pk H)) := by
  refine congrArg₂ (Stage.mk _ _ _ · · _) (funext fun s => ?_) (funext fun s => ?_) <;> split_ifs with e
  · rw [e, update_self]; exact encrypt_opened size ..
  · rw [update_of_ne e]
  · rw [e, update_self]; exact preKey_setCoins size rfl
  · rw [update_of_ne e]

variable (other : ∀ s, s ≠ n → xs s ≠ x)
include other

theorem stageWith_eq (h : SameOff x H H') (K) : stageWith n pk ζ xs σ K H' =
    { stageWith n pk ζ xs σ K H with hash := H', recover := recoverBySearch H' pk } := by
  unfold stageWith
  refine congrArg₂ (Stage.mk _ _ _ · · _) (funext fun s => ?_) (funext fun s => ?_)
  · exact ite_congr rfl (fun _ => rfl) fun e => h.encrypt_eq (other s e) pk
  · exact ite_congr rfl (fun _ => rfl) fun e => h.preKey_eq (other s e) pk

variable {K : Seed} {final final' : L.params.Hash} (same : ∀ q, seedOf q ≠ K → final' q = final q)
include same

theorem opening_replaces (size : Sizes L.params) (salt : x ∘ inl = xs n ∘ inl) (H : L.params.Hash) :
    Replaces (pk ∘ inl) x H
    (flaggedBy X n φ (stageWith n pk ζ xs σ K (σ.opened pk x K (σ.hash pk H))) final')
    (fun H => flaggedBy X n φ.blind (stageWith n pk ζ xs σ 0 (σ.hash pk H)) final)
    fun k q => keyRead X (stageWith n pk ζ xs σ 0 (σ.hash pk H)) x k q = K := by
  have sum (H) : chainSum (σ.hash pk H) = chainSum H := chainSum_congr (σ.agree pk H 6)
  have keys {H'} (h : SameOff x H H') {s} (ne : s ≠ n) :
      preKey (σ.hash pk H') pk (xs s) = preKey (σ.opened pk x K (σ.hash pk H)) pk (xs s) := by
    rw [(σ.sameOff pk h).preKey_eq (other s ne), Shape.opened, sameOff_setCoins.preKey_eq (other s ne)]
  refine ⟨fun H' h q eq outside (unused : seedOf q ≠ K) => ?_,
    fun ct unused => ⟨tagEnd (X.relabel pk ct), fun H' h tag => ?_⟩⟩
  · refine flaggedBy_eq X n φ (Stage.oracles_hash_eq X (same q unused).symm ((σ.hash_eq pk h eq).trans
      (setCoins_of_not_inStream (by rwa [InStream, sum])).symm))
      (fun used => unused (used.2.trans (ite_eq_left rfl))) fun s ne => ?_
    simp only [Stage.usesPreKey, stageWith, ite_eq_right ne, keys h ne]
  -- In both worlds the ciphertext is not that of `x`, or is refused.
  let st := stageWith n pk ζ xs σ 0 (σ.hash pk H)
  have accepted {G} (h : SameOff x (σ.hash pk H) G) (K)
      (ne : st.challenge n ≠ X.relabel pk ct → encrypt G pk x ≠ X.relabel pk ct) :
      (stageWith n pk ζ xs σ K G).accepted X ct =
        Stage.accepted X { st with recover := recoverExcept x st.hash st.pk } ct := by
    rw [stageWith_eq n pk ζ xs σ other h]
    exact ite_congr rfl (fun _ => rfl) fun new => h.recover_eq (ne fun e => new ⟨n, e⟩)
  have before := accepted (σ.sameOff pk h) 0 fun _ => encrypt_ne rfl fun e => tag <| by
    rwa [tagInput, sum, (σ.agree pk H' 5).apply (by decide)] at e
  have after := accepted (G := σ.opened pk x K (σ.hash pk H)) sameOff_setCoins K fun new => by
    rw [encrypt_opened size, salt]
    exact fun e => new ((ite_eq_left rfl).trans e)
  change (Stage.accepted X { st with recover := recoverExcept x st.hash st.pk } ct).getD ζ ≠ K at unused
  generalize Stage.accepted X { st with recover := recoverExcept x st.hash st.pk } ct = a at *
  refine flaggedBy_eq X n φ ?_ ?_ fun s ne => ?_
  · simp only [Stage.oracles, before, after]
    simp only [stageWith, derive_eq X same unused]
  · simp only [Stage.usesPreKey, after]
    exact fun e => unused (e.trans (ite_eq_left rfl))
  · simp only [Stage.usesPreKey, before, after]
    simp only [stageWith, ite_eq_right ne, keys h ne]

/-- The lemma on the chain, for one message and one pre-key. -/
theorem opening_unnoticed (size : Sizes L.params) (salt : x ∘ inl = xs n ∘ inl)
    {E : QuantumProgram (L.queries.flagged m) (L.params.Challenge S) Unit} (hE : E.Within r) {random}
    (key : real = true → X.derive final' pk K (σ.ciphertext (xs n ∘ inl)) = random n) :
    let before := detached X n φ.blind real pk ζ xs σ final random
    let after (H) := stageWith n pk ζ xs σ K (σ.opened pk x K (σ.hash pk H))
    Similar ((unif L.params.Hash).ex fun H =>
        2 * oneIf (¬ ∀ s, s ≠ n → preKey (σ.hash pk H) pk (xs s) ≠ K) +
        E.load (before H).1 (layerFactor r L.params.κ) (fun k q => pointWeight x k q +
          2 ^ 17 * oneIf (keyRead X (stageWith n pk ζ xs σ 0 (σ.hash pk H)) x k q = K)) (before H).2)
      ((unif L.params.Hash).ex fun H =>
        E.accepts (flaggedBy X n φ (after H) final') ((after H).inputWith X final' real random))
      ((unif L.params.Hash).ex fun H => E.accepts (before H).1 (before H).2) := by
  intro before after
  have := size.chain
  refine replacement_unnoticed (seed := pk ∘ inl) size.short hE (fun H H' h => ?_)
    (fun _ => E.isProbability ..) fun H distinct =>
    ⟨_, opening_replaces X n φ pk ζ xs σ other same size salt H, congrArg _ ?_⟩
  · replace h := σ.sameOff pk h
    refine ⟨forall₂_congr fun s ne => by rw [h.preKey_eq (other s ne)], ?_, ?_⟩
    · simp only [before, detached, stageWith_eq n pk ζ xs σ other h, Stage.input]
    · rw [stageWith_eq n pk ζ xs σ other h]
      funext k q
      cases k <;> simp only [keyRead, h.recoverExcept_eq, Stage.accepted, stageWith]
      congr
  · rw [show after H = _ from stageWith_eq n pk ζ xs σ other sameOff_setCoins K]
    simp only [Stage.inputWith, before, detached]
    refine Stage.input_congr X ?_ ?_ ?_ (funext fun s => ?_)
    iterate 3 simp only [stageWith]
    cases real
    · simp
    by_cases e : s = n
    · simp [stageWith, e, key]
    · simp only [stageWith, e, ite_true, ite_false, ne_eq, not_false_eq_true, and_self]
      exact derive_eq X same (distinct s e) ..

end ShannonKEM.KEM.Planting
