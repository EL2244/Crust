import ShannonKEM.Quantum.Simulation.Answering
import ShannonKEM.Quantum.Simulation.ReadingTags
import ShannonKEM.Quantum.Simulation.Sources
/-!
# Staging a whole game

A run receives a label and the common input of its batch. It recombines that input, and computes the
table, the challenge and the attacker's input. Then it can answer all her queries.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params HashQuery
variable {Ω B Block : Type} {L : QuantumLevel} {n u width w S ν g d : ℕ}

scoped instance : Finite (L.queries.flagged 3).Kind :=
  Finite.of_surjective (fun b : Bool => cond b Request.hash .decaps) fun
    | .hash => ⟨true, rfl⟩
    | .decaps => ⟨false, rfl⟩

scoped instance : ∀ k, Fintype ((L.queries.flagged 3).Query k)
  | .hash => (inferInstance : Fintype L.params.HashInput)
  | .decaps => (inferInstance : Fintype L.params.CiphertextPosition)

scoped instance : ∀ k, Fintype ((L.queries.flagged 3).Answer k)
  | .hash => (inferInstance : Fintype (Fin 1088 ⊕ Fin 3))
  | .decaps => (inferInstance : Fintype ((Unit ⊕ Fin L.params.keyLength) ⊕ Fin 3))

theorem Stores.pull {Ω' : Type} {π : Ω' → Ω} {K : Set (Item Ω)} {K' : Set (Item Ω')}
    {st : Ω → L.params.Stage S} (h : Stores K st) (kept : ∀ i ∈ K, i.pull π ∈ K') :
    Stores K' fun ω => st (π ω) :=
  ⟨fun b => kept _ (h.constants b), bitsOf_pull kept h.pk, bitsOf_pull kept h.ζ,
    fun s => bitsOf_pull kept (h.challenge s), fun s => bitsOf_pull kept (h.preKey s),
    kept _ h.challenges, kept _ h.preKeys⟩

/-- Encrypt the points `x`, and store the ciphertexts with their pre-keys. -/
theorem Prepares.stores {R : Ω → RandomFunction} {K₀ K} {c : ℕ} (h : Prepares R K₀ c K)
    {st : Ω → L.params.Stage S} (fits : Fits L n) (facts : L.Facts) (few : S ≤ 2 ^ 20)
    (constants : HasConstants K) {H : Ω → L.params.Hash} (hash : Evaluates R K 550000 H)
    (pk : bitsOf (fun ω => (st ω).pk) ⊆ K) (ζ : bitsOf (fun ω => (st ω).ζ) ⊆ K) (x : Fin S → L.params.Point)
    (honest : ∀ ω s, encrypt (H ω) (st ω).pk (x s) = (st ω).challenge s ∧
      preKey (H ω) (st ω).pk (x s) = (st ω).preKey s) :
    ∃ K', K ⊆ K' ∧ Stores K' st ∧ Prepares R K₀ (c + 2 ^ 63) K' := by
  have costs := fits.costs
  have each (s) : Known R K (5 * 2 ^ 40) fun ω => (st ω).challenge s ⧺ (st ω).preKey s :=
    ((known_of_circuit facts.encrypt_circuit hash (.given pk) (.const (x s))).append
      (known_of_circuit facts.preKey_circuit hash (.given pk) (.const (x s)))).congr (by omega)
      fun ω _ => by rw [(honest ω s).1, (honest ω s).2]
  obtain ⟨K₁, sub₁, encrypted, h⟩ := h.bits (Known.le (m := 2 ^ 20 * (5 * 2 ^ 40)) (.family each)
    (Nat.mul_le_mul_right _ (by count_positions)))
  have challenge (s) : bitsOf (fun ω => (st ω).challenge s) ⊆ K₁ :=
    bitsOf_subset.2 fun i => encrypted ⟨(s, inl i), rfl⟩
  have key (s) : bitsOf (fun ω => (st ω).preKey s) ⊆ K₁ := bitsOf_subset.2 fun i => encrypted ⟨(s, inr i), rfl⟩
  obtain ⟨K₂, sub₂, challenges, h⟩ := h.list challenge few fits.positions.1
  obtain ⟨K₃, sub₃, keys, h⟩ := h.list (fun s _ hi => sub₂ (key s hi)) few (by count_positions)
  have sub : K ⊆ K₃ := fun _ hi => sub₃ (sub₂ (sub₁ hi))
  exact ⟨K₃, sub, ⟨fun b => sub (constants b), fun _ hi => sub (pk hi), fun _ hi => sub (ζ hi),
    fun s _ hi => sub₃ (sub₂ (challenge s hi)), fun s _ hi => sub₃ (sub₂ (key s hi)), sub₃ challenges, keys⟩,
    h.le (by omega)⟩

/-- How a run turns its input into a game. -/
structure Staging (L : QuantumLevel) (S u width w : ℕ) (B Block : Type) where
  advice : Advice L S
  draws : Sources L.params u S width w
  cell : B → Block × Fin width
  /-- Where the input has the vectors of the public key. -/
  vectors : Fin L.params.ℓA × Fin L.params.k → B
  /-- How the rows of the hash function are changed. -/
  changes : Bits B → Changes L.params
  confined (data) : Confined (changes data)
  known {Ω : Type} {R : Ω → RandomFunction} {K} {data : Ω → Bits B} :
    Known R K 0 data → ∀ i r, KnownBit R K (2 ^ 20) fun ω => changes (data ω) i r

namespace Staging
variable (T : Staging L S u width w B Block) (X : L.params.Implementation) (real : Bool)

section
variable (F : RunFunction) (x : Bits (B ⊕ Block × Fin w))

/-- The input of the test, in the run with the random function `F`. -/
abbrev data : Bits B := recombined T.cell (T.draws.Θ F) x

/-- The stage of that run. -/
abbrev stage : L.params.Stage S :=
  T.advice.stage T.draws.split (T.draws.hash F) (T.draws.pads F) (T.data F x ∘ T.vectors)
    (T.changes (T.data F x))

/-- Its answers to hash queries. -/
abbrev reply (q : Bits L.params.HashInput) : Bits (Fin 1088 ⊕ Fin 3) :=
  T.advice.reply T.draws.split (T.draws.hash F) (T.draws.final F) (T.draws.pads F) q
    (T.advice.entry (T.changes (T.data F x)) (T.advice.address q))

/-- The attacker's oracles. -/
def oracles : (L.queries.flagged 3).Oracles :=
  withFlags ((T.stage F x).oracles X (T.draws.final F)) ((T.stage F x).flags X T.advice.focus)

/-- Her input. -/
def input : Bits (L.params.Challenge S) := inputOf X real (T.stage F x) (T.draws.final F) (T.draws.keys F)

theorem reply_eq (q) : T.reply F x q = T.oracles X F x .hash q := by
  rw [reply, T.advice.reply_eq _ _ _ _ X (T.data F x ∘ T.vectors) (T.confined _), oracles, stage]
  generalize T.advice.stage _ _ _ _ _ = st
  rfl

include X in
/-- The run encrypts with its own answers, since encryption does not read the final hash function. -/
theorem encrypts : encrypt (fun q => T.reply F x q ∘ inl) = encrypt (T.stage F x).hash ∧
    preKey (fun q => T.reply F x q ∘ inl) = preKey (T.stage F x).hash := by
  have agree (use : ℕ) (h : use < 20) : Agree use (fun q => T.reply F x q ∘ inl) (T.stage F x).hash :=
    fun q hq => by
      beta_reduce
      rw [reply, T.advice.reply_eq _ _ _ _ X (T.data F x ∘ T.vectors) (T.confined _), Sum.elim_comp_inl,
        ite_eq_right (by omega)]
  exact ⟨encrypt_congr (agree 1 (by decide)) (agree 2 (by decide)) (agree 5 (by decide)) (agree 6 (by decide)),
    preKey_congr (agree 5 (by decide)) (agree 6 (by decide))⟩

end

/-- What a run has stored when it starts the attacker. -/
structure Ready (K : Set (Item (OneRun (B ⊕ Block × Fin w)))) : Prop where
  label : bitsOf OneRun.label ⊆ K
  given : bitsOf OneRun.input ⊆ K
  Θ (χ) : bitsOf (fun ω : OneRun _ => T.draws.Θ ω.function χ) ⊆ K
  memory : tableOf (fun ω : OneRun _ => T.advice.entry (T.changes (T.data ω.function ω.input))) ∈ K
  stores : Stores K fun ω : OneRun _ => T.stage ω.function ω.input
  input : bitsOf (fun ω : OneRun _ => T.input X real ω.function ω.input) ⊆ K

/-- **The preparation of a run.** -/
theorem prepare [Fintype B] (small : Fintype.card B ≤ 2 ^ 40 ∧ width ≤ 2 ^ 20 ∧ w ≤ 1088) (fits : Fits L n)
    (facts : L.Facts) (few : S ≤ 2 ^ 20) :
    ∃ K, Prepares Prod.fst (bitsOf Prod.snd) (2 ^ 64) K ∧ T.Ready X real K := by
  have costs := fits.costs
  obtain ⟨K₁, all, constants, h⟩ := (Prepares.start (R := Prod.fst)
    (K₀ := bitsOf (Prod.snd : OneRun (B ⊕ Block × Fin w) → _))).bits (.const (id : Bits Bit))
  replace constants : HasConstants K₁ := fun b => constants ⟨b, rfl⟩
  have label : bitsOf OneRun.label ⊆ K₁ := bitsOf_subset.2 fun i => all ⟨inl i, rfl⟩
  have given : bitsOf OneRun.input ⊆ K₁ := bitsOf_subset.2 fun i => all ⟨inr i, rfl⟩
  -- The recombined input, and the table.
  obtain ⟨K₂, sub₂, drawn, h⟩ := h.bits (Known.le (m := 2 ^ 20 * 2 ^ 20)
    (.family (T.draws.known_Θ Prod.fst constants label)) (Nat.mul_le_mul_right _ (by count_positions)))
  have x := (Known.given (R := Prod.fst) given).more sub₂
  obtain ⟨K₃, sub₃, data, h⟩ := h.bits (u := fun ω : OneRun _ => T.data ω.function ω.input)
    (.bitwise (n := 2200) small.1 fun b => Known.congr (Known.gate (· + ·) (x.bit (inl b))
      (((Known.given drawn).comp (Prod.mk (T.cell b).2)).innerProduct
        (x.comp fun g => inr ((T.cell b).1, g)))) (by count_positions)
      fun _ _ => by simp only [recombined, dotProduct])
  obtain ⟨D, room, outside⟩ := T.advice.exists_support fits
  obtain ⟨K₄, sub₄, -, memory, h⟩ := h.entries
    (T := fun ω : OneRun _ => T.advice.entry (T.changes (T.data ω.function ω.input)))
    (fun a => (T.advice.known_entry (T.known (.given data)) a).le (by omega))
    (fun _ a ha => (outside a ha).2 _) ⟨by omega, by count_positions⟩
  have sub : K₁ ⊆ K₄ := fun _ hi => sub₄ (sub₃ (sub₂ hi))
  replace constants : HasConstants K₄ := fun b => sub (constants b)
  replace label : bitsOf OneRun.label ⊆ K₄ := fun _ hi => sub (label hi)
  -- The challenge.
  obtain ⟨K₅, sub₅, stores, h⟩ := h.stores (st := fun ω : OneRun _ => T.stage ω.function ω.input) fits facts few
    constants (H := fun ω q => T.reply (OneRun.function ω) (OneRun.input ω) q ∘ inl)
    (fun _ sub _ hq => (T.advice.evaluates_reply
      (reply := fun ω : OneRun _ => T.advice.reply T.draws.split (T.draws.hash ω.function)
        (T.draws.final ω.function) (T.draws.pads ω.function)) constants memory
      (T.draws.replies Prod.fst constants label _ _ _).circuit sub hq).comp inl)
    (bitsOf_subset.2 fun | inl i => constants (T.advice.seed i) | inr i => sub₄ (data ⟨T.vectors i, rfl⟩))
    (constants.bits T.advice.ζ) T.advice.points fun ω s => by
      rw [(T.encrypts X _ _).1, (T.encrypts X _ _).2]
      simp only [Advice.stage, simulatedStage, and_self]
  replace label : bitsOf OneRun.label ⊆ K₅ := fun _ hi => sub₅ (label hi)
  obtain ⟨K, last, input, h⟩ := h.bits (known_input X fits few real stores
    ((T.draws.evaluates_final Prod.fst stores.constants label).le (by omega))
    (random := fun ω : OneRun _ => T.draws.keys ω.function)
    fun s => (T.draws.known_keys Prod.fst stores.constants label s).le (by omega))
  exact ⟨K, h.le (by omega), fun _ hi => last (label hi), fun _ hi => last (sub₅ (sub (given hi))),
    fun χ => bitsOf_subset.2 fun g => last (sub₅ (sub₄ (sub₃ (drawn ⟨(χ, g), rfl⟩)))), last (sub₅ memory),
    stores.more last, input⟩

namespace Ready
variable {T X real} {K K' : Set (Item (OneRun (B ⊕ Block × Fin w)))} (ready : T.Ready X real K)
include ready

theorem replies (K') (sub : K ⊆ K') : Replies Prod.fst K' 506000 2250 420000 fun (ω : OneRun _) z =>
    T.advice.reply T.draws.split (T.draws.hash ω.function) (T.draws.final ω.function)
      (T.draws.pads ω.function) (z ∘ inl) (z ∘ inr) :=
  T.draws.replies Prod.fst (fun b => sub (ready.stores.constants b)) (fun _ hi => sub (ready.label hi)) _ _ _

/-- **Runs that are ready can supply the attacker's view**, given a gadget for her queries in
superposition. -/
theorem canSupply (fits : Fits L n) (facts : L.Facts) (sub : K ⊆ K') {setup : ℕ}
    (prepare : Prepares Prod.fst (bitsOf Prod.snd) setup K')
    (gadget : CanAddTogether ν K' g d fun ω => T.reply ω.function ω.input) :
    CanSupplyBatch ν (T.oracles X) (T.input X real) setup 600 (g + 2182) (d + 2) := by
  have answer : 2 * Fintype.card ((L.queries.flagged 3).Answer (L.queries.flagged 3).hash) = 2182 :=
    (by count_positions : 2 * Fintype.card (Fin 1088 ⊕ Fin 3) = 2182)
  have hash {Ω : Type} {π : Ω → OneRun _} {K'' : Set (Item Ω)} (kept : ∀ i ∈ K, i.pull π ∈ K'') :
      Evaluates (fun ω => (π ω).1) K'' 550000 fun ω => T.reply (π ω).function (π ω).input := by
    have constants := (ready.stores.pull kept).constants
    have memory := tableOf_pull kept ready.memory
    exact T.advice.evaluates_reply (reply := fun ω => T.advice.reply T.draws.split
      (T.draws.hash (π ω).function) (T.draws.final (π ω).function) (T.draws.pads (π ω).function)) constants
      memory (T.draws.replies _ constants (bitsOf_pull kept ready.label) _ _ _).circuit
  rw [← answer]
  refine prepare.batch (fun _ hi => sub (ready.input hi)) ?_
    (gadget.congr le_rfl le_rfl fun _ => T.reply_eq X _ _)
  rintro (_ | _)
  · refine ⟨550000, ?_, fun Ω π K'' kept => (hash fun i hi => kept i (sub hi)).congr le_rfl
      fun _ q => congrFun (T.reply_eq X _ _ q)⟩
    show Fintype.card L.params.HashInput + _ + Fintype.card (Fin 1088 ⊕ Fin 3) ≤ 600 * 150562
    have := fits.sizes
    count_positions
  refine ⟨598 * L.d, ?_, fun Ω π K'' kept => ?_⟩
  · show Fintype.card L.params.CiphertextPosition + _ +
      Fintype.card ((Unit ⊕ Fin L.params.keyLength) ⊕ Fin 3) ≤ 600 * L.d
    obtain ⟨sizes, costs, positions⟩ := And.intro fits.sizes (And.intro fits.costs fits.positions)
    have : Fintype.card ((Unit ⊕ Fin L.params.keyLength) ⊕ Fin 3) ≤ 400 := by count_positions
    omega
  replace kept (i) (hi : i ∈ K) := kept i (sub hi)
  have stores := ready.stores.pull kept
  have label := bitsOf_pull kept ready.label
  refine evaluates_decaps X fits facts stores ⟨fun ω q => T.reply (π ω).function (π ω).input q ∘ inl, _,
    fun _ sub _ hq => (hash kept sub hq).comp inl,
    evaluates_point T.draws.split (T.draws.evaluates_pads _ stores.constants label), fun ω ct => ?_⟩
    ((T.draws.evaluates_final _ stores.constants label).le (by omega)) T.advice.focus
  beta_reduce
  rw [(T.encrypts X _ _).1, (T.encrypts X _ _).2]
  simp only [Advice.stage, simulatedStage, recoverBySearch_eq]

end Ready
end Staging
end ShannonKEM.KEM.Simulation
