import OneWayHelp.Separation.RandomTables
import OneWayHelp.Machines.Primitives
import OneWayHelp.Machines.Queries
import OneWayHelp.Machines.Injective
import Shared.Complexity.Machines.Universal
import Shared.Cryptography.Efficient

/-!
# Efficient adversaries

Two facts about polynomial-time oracle machines are needed: there are only countably many of them, and they are frugal
with their queries.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Shared Function

variable {Ω Ω' : Type} [Oracle Ω] [Oracle Ω'] {Θ : ℕ → Type} [∀ n, Oracle (Θ n)]

/-! ## Countably many machines -/

theorem countable_polyTime (X Y : Type) [Coded X] [Coded Y] : Countable {f : X → Y // PolyTime f} := by
  have described (f : {f : X → Y // PolyTime f}) :
      ∃ d : List Bool, ∀ x, ∃ t, (TuringMachine.ofString d).Outputs (encode x) (encode (f.1 x)) t := by
    obtain ⟨M, c, h⟩ := f.2
    obtain ⟨d, hd⟩ := TuringMachine.exists_description M
    exact ⟨d ++ [], fun x => by rw [hd]; exact ⟨_, h x⟩⟩
  choose d t h using described
  exact Injective.countable (f := d) fun f g same =>
    Subtype.ext (funext fun x => encode_injective ((h f x).unique (same ▸ h g x)))

/-- The hypothesis says that an object is determined by its answers. -/
theorem countable_blackBox (determined : Injective (ask (Ω := Ω'))) : Countable {F : Ω → Ω' // BlackBox F} := by
  have := countable_polyTime (Query Ω') ℕ
  have := countable_polyTime (Query Ω' × List (Answer Ω)) (Query Ω)
  have := countable_polyTime (Query Ω' × List (Answer Ω)) (Answer Ω')
  choose M time runs using fun F : {F : Ω → Ω' // BlackBox F} => F.2
  refine Injective.countable (f := fun F => (Subtype.mk (p := (PolyTime ·)) _ (time F).rounds,
    Subtype.mk (p := (PolyTime ·)) _ (time F).query, Subtype.mk (p := (PolyTime ·)) _ (time F).output)) fun F G h => ?_
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  have same : M F = M G :=
    (congr (congr (congrArg OracleAlgorithm.mk h.1) (congrArg curry h.2.1)) (congrArg curry h.2.2) :)
  exact Subtype.ext (funext fun O => determined (by rw [← runs, ← runs, same]))

theorem countable_adversaries (determined : ∀ n, Injective (ask (Ω := Θ n))) :
    Countable {A : Ω → ∀ n, Law (Θ n) // BlackBoxPPT A} := by
  have := countable_polyTime ℕ ℕ
  have (coins : {f : ℕ → ℕ // PolyTime f}) := countable_blackBox (Ω := Ω) (Ω' := ∀ n, Str (coins.1 n) → Θ n)
    (ask_injective_family fun n => ask_injective_family fun _ => determined n)
  refine Surjective.countable
    (f := fun m : Σ coins : {f : ℕ → ℕ // PolyTime f}, {F : Ω → ∀ n, Str (coins.1 n) → Θ n // BlackBox F} =>
      ⟨fun O n => law (m.2.1 O n), m.1.1, m.2.1, m.1.2, m.2.2, fun _ _ => rfl⟩) ?_
  rintro ⟨A, coins, F, few, time, draws⟩
  exact ⟨⟨⟨coins, few⟩, F, time⟩, Subtype.ext (funext fun O => funext fun n => (draws O n).symm)⟩

/-! ## Few queries -/

variable {I α β : Type} {R : I → Type} {size : I → ℕ} {Φ : World → (∀ i, R i) → Ω} {allowed : I → Prop} {p q : ℕ}

theorem Reads.of_comp [Nonempty α] {f : World → (∀ i, R i) → α} {g : α → β} (inj : Injective g)
    (h : Reads allowed q fun Z t => g (f Z t)) : Reads allowed q f :=
  (h.map (invFun g)).congr fun _ _ => leftInverse_invFun inj _

theorem Within.reads {X Y : Type} {P : X → Prop} {A : QueryAlg X Y α} {O : World → (∀ i, R i) → X → Y}
    (h : Within P p A) (each : ∀ x, P x → Reads allowed q fun Z t => O Z t x) :
    Reads allowed (p * q) fun Z t => A.run (O Z t) := by
  induction h with
  | ret n y => exact .const y
  | ask hx _ ih => exact ((each _ hx).bind ih).mono (by rw [Nat.succ_mul, Nat.add_comm])

/-- The oracle `Φ` is made from the helper and the table. A query of length `n` to it takes `poly(n)` queries, to the
helper and to entries of size `poly(n)`. -/
def Cheap (size : I → ℕ) (Φ : World → (∀ i, R i) → Ω) : Prop :=
  ∃ b, PolyBounded b ∧ ∀ n x, (enc x).size ≤ n → Reads (size · ≤ b n) (b n) fun Z t => ask (Φ Z t) x

theorem Cheap.blackBox (h : Cheap size Φ) {F : Ω → Ω'} (hF : BlackBox F) : Cheap size fun Z t => F (Φ Z t) := by
  obtain ⟨b, poly, reads⟩ := h
  obtain ⟨c, machine⟩ := hF.exists_queryAlg
  refine ⟨fun n => (n + 1) ^ c * b ((n + 1) ^ c), by fun_prop, fun n x short => ?_⟩
  obtain ⟨A, within, runs⟩ := machine x
  simp only [codeLength_eq] at within
  have le : ((enc x).size + 1) ^ c ≤ (n + 1) ^ c := Nat.pow_le_pow_left (Nat.succ_le_succ short) c
  exact (((within.mono le fun _ h => h.trans le).reads (reads _)).mono_allowed
    fun _ h => h.trans (Nat.le_mul_of_pos_left _ (by positivity))).congr fun _ _ => runs _

/-- An efficient adversary with a cheap oracle reads little, in any game whose challenges have polynomial length. -/
theorem Cheap.reads [∀ n, Nonempty (Answer (Θ n))] (h : Cheap size Φ) {A : Ω → ∀ n, Law (Θ n)} (hA : BlackBoxPPT A)
    (short : Bounded enc fun n => Query (Θ n)) :
    ∃ q, PolyBounded q ∧ ∀ n, ∃ (coins : ℕ) (B : World → (∀ i, R i) → Str coins → Θ n),
      (∀ Z t, A (Φ Z t) n = law (B Z t)) ∧ ∀ r x, Reads (size · ≤ q n) (q n) fun Z t => ask (B Z t r) x := by
  obtain ⟨coins, F, few, time, draws⟩ := hA
  obtain ⟨b, poly, reads⟩ := h.blackBox time
  have few := few.ptime
  obtain ⟨m, hm, coinLength⟩ : Bounded enc fun n => Str (coins n) := by polytime
  obtain ⟨k, hk, queryLength⟩ := short
  refine ⟨fun n => b ((enc n).size + (m n + k n + 1) + 1),
    poly.comp (polyBounded_of_pbound ((PBound.size.add ((hm.add hk).add (.const 1))).add (.const 1))),
    fun n => ⟨coins n, fun Z t => F (Φ Z t) n, fun _ _ => draws _ n, fun r x => ?_⟩⟩
  exact .of_comp (g := fun a => (⟨n, r, a⟩ : Σ n, Σ _ : Str (coins n), Answer (Θ n))) (fun _ _ h => by simpa using h) <|
    reads _ ⟨n, r, x⟩ (Nat.succ_le_succ (Nat.add_le_add_left
      (Nat.succ_le_succ (Nat.add_le_add (coinLength n r) (queryLength n x))) _))

instance {κ : Param} : Nonempty (Answer (Attack κ)) := ⟨.inr 0⟩

theorem bounded_challenge : Bounded enc fun n : ℕ => Query (Attack (.ceil n)) :=
  (by polytime : Bounded enc fun n : ℕ => Session (.ceil n) × Reply (.ceil n) ⊕
    (Session (.ceil n) × Reply (.ceil n)) × (Index (.ceil n) → Option (Block (.ceil n))))

theorem Cheap.frugal (h : Cheap size Φ) {A : Ω → ∀ n, Law (Attack (.ceil n))} (hA : BlackBoxPPT A) :
    Frugal size fun Z t => A (Φ Z t) := by
  obtain ⟨q, poly, h⟩ := h.reads hA bounded_challenge
  refine ⟨q, poly, fun n => ?_⟩
  obtain ⟨coins, B, draws, reads⟩ := h n
  exact ⟨coins, B, draws, fun r c => .of_comp Sum.inl_injective (reads r (.inl c)),
    fun r c => .of_comp Sum.inr_injective (reads r (.inr c))⟩

/-- **Equation (13.1).** If the entries of the table are stable, then for most oracles the helper is secure against
every efficient adversary. -/
theorem Cheap.mostly_secure [∀ i, Nonempty (R i)] [∀ i, TopologicalSpace (R i)] [∀ i, DiscreteTopology (R i)]
    (h : Cheap size Φ) {ν : ∀ i, World → Law (R i)} {b : ℕ → ℕ} (poly : PolyBounded b) (mono : Monotone b)
    (stable : ∀ (κ : Param) i, StableAt κ (b (size i) / 2 ^ κ.val) (ν i)) :
    HoldsExcept (randomOracles ν) (1 / 4) fun ω => helper.SecureRelativeTo (Φ ω.1 ω.2) (World.toHelper ω.1) :=
  have := countable_adversaries (Ω := Ω) (Θ := fun n => Attack (.ceil n)) fun _ => ask_injective_attack
  (mostly_unbroken poly mono stable fun A : {A : Ω → ∀ n, Law (Attack (.ceil n)) // BlackBoxPPT A} => h.frugal A.2).imp
    fun _ secure A hA => secure ⟨A, hA⟩

/-- A query is at least as long as its security parameter. -/
theorem fst_le_size {X : ℕ → Type} [∀ n, Coded (X n)] (x : Σ n, X n) : x.1 ≤ (enc x).size := by
  change _ ≤ (enc x.1).size + (enc x.2).size + 1
  rw [size_enc_nat]
  omega

theorem param_le_size (x : Query (∀ κ, Helper κ)) : x.1.val ≤ (enc x).size :=
  fst_le_size (X := fun _ => Query (Helper x.1)) ⟨x.1.val, x.2⟩

/-- The helper, together with a family of oracles each of whose answers comes from one entry of the table. -/
theorem cheap_pair {E : (∀ i, R i) → ∀ n, Θ n} {b : ℕ → ℕ} (poly : PolyBounded b) (mono : Monotone b)
    (one : ∀ n x, ∃ (i : I) (f : R i → Answer (Θ n)), size i ≤ b n ∧ ∀ t, f (t i) = ask (E t n) x) :
    Cheap size fun Z t => (E t, Z.toHelper) := by
  refine ⟨fun n => b n + 1, poly.add (.const 1), ?_⟩
  rintro n (x | x) short
  · obtain ⟨i, f, small, answer⟩ := one x.1 x.2
    have le : x.1 ≤ n := (fst_le_size x).trans (Nat.le_trans (Nat.le_succ_of_le (Nat.le_add_left ..)) short)
    have entry :=
      Reads.table (R := R) (allowed := (size · ≤ b n + 1)) (i := i) (Nat.le_succ_of_le (small.trans (mono le)))
    let tag (a : Answer (Θ x.1)) : Answer ((∀ n, Θ n) × ∀ κ, Helper κ) := .inl ⟨x.1, a⟩
    exact ((entry.map fun a => tag (f a)).mono (Nat.le_add_left ..)).congr fun _ t => congrArg tag (answer t)
  · exact ((Reads.helper x).map Sum.inr).mono (Nat.le_add_left ..)

theorem Cheap.swap {Φ : World → (∀ i, R i) → Ω × Ω'} (h : Cheap size Φ) : Cheap size fun Z t => (Φ Z t).swap := by
  obtain ⟨b, poly, reads⟩ := h
  refine ⟨fun n => b (n + 2), by fun_prop, fun n x short => ?_⟩
  refine ((reads (n + 2) (Sum.swap x) ?_).map Sum.swap).congr fun _ _ => by cases x <;> rfl
  rcases x with x | x
  · change 1 + (enc x).size + 1 ≤ n at short
    change 3 + (enc x).size + 1 ≤ _
    omega
  · change 3 + (enc x).size + 1 ≤ n at short
    change 1 + (enc x).size + 1 ≤ _
    omega

end OneWayHelp
