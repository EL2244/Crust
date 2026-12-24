import QuantumSponge.Parties.Runs
import QuantumSponge.Parties.Mean
import QuantumSponge.Hashing.Padding
import QuantumSponge.Definitions.Games
import QuantumSponge.Definitions.Circuits
import QuantumSponge.Attack.Tightness
import QuantumSponge.Attack.LengthExtension
import QuantumSponge.Games.Numbers

/-! # Tests of the model

The numbers in the statements are probabilities, a simulator learns nothing without queries, games pass their messages on, the
hypotheses on padding can be met, and indifferentiability fails where it should. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
open MeasureTheory (Integrable)
open scoped Kronecker
variable {Φ Q Z Msg : Type} [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z] [DecidableEq Msg] {length : Msg → ℕ∞} {b : ℕ}

/-! ## The two worlds -/

theorem isUnitary_hashQuery (H : Hash Msg) (T : Finset (Msg × ℕ)) : IsUnitary (hashQuery length H T) := isUnitary_standardOracle _

/-- There are simulators for every number of queries, so `Tightness` speaks about something. -/
theorem exists_simulator (length : Msg → ℕ∞) (n : ℕ) : ∃ S : Simulator Q length, ∀ t, S.queries t = n :=
  ⟨{ Party.fixed () fun _ _ => 1 with
      queries := fun _ => n, requests := fun _ => ∅
      usesQueries := fun _ => usesQueries_of_queryImplements (queryImplements_unused _ isUnitary_one n) }, fun _ => rfl⟩

/-- A simulator can neither lose amplitude nor create it. -/
theorem Simulator.isIsometry_call (S : Simulator Q length) (H : Hash Msg) (t : ℕ) : IsIsometry (S.call H t) :=
  (S.usesQueries t).queryImplements.isIsometry (k := H) (isUnitary_one.either (isUnitary_hashQuery H _))

/-- A call without queries does not depend on the hash function. -/
theorem Simulator.blind_without_queries (S : Simulator Q length) {t : ℕ} (none : S.queries t = 0) (H H' : Hash Msg) :
    S.call H t = S.call H' t := by
  obtain ⟨w, enter, leave, U, -, isometry, -, computes⟩ := none ▸ S.usesQueries t
  simp only [evolve, Matrix.one_mul] at computes
  have same := congrArg (leaveᴴ * ·) ((computes H).symm.trans (computes H'))
  simpa only [← Matrix.mul_assoc, isometry.conjTranspose_mul, Matrix.one_mul] using same

/-- The probabilities of the two outputs add up to 1 in the real world, ... -/
theorem real_total (answer : Φ → Z → Word b) (φ : Φ) (H : Hash Msg) (D : HashDistinguisher (Z × Word b) Msg) :
    D.acceptance (.oracle answer) φ (hashQuery length H) + D.probFrom (.oracle answer) φ (hashQuery length H) false 0 (ket ((), ())) = 1 :=
  (D.probFrom_true_add_false (S := .oracle answer) (fun _ => (isUnitary_standardOracle _).kronecker isUnitary_one)
    (isUnitary_hashQuery H) 0 _).trans (normSq_ket _)

/-- ... and in the ideal world. -/
theorem ideal_total (S : Simulator Q length) (H : Hash Msg) (D : HashDistinguisher Q Msg) :
    D.acceptance S.toParty H (hashQuery length H) + D.probFrom S.toParty H (hashQuery length H) false 0 (ket ((), S.start)) = 1 :=
  (D.probFrom_true_add_false (S.isIsometry_call H) (isUnitary_hashQuery H) 0 _).trans (normSq_ket _)

/-! ## The integrals over a random oracle exist -/

/-- A run depends on finitely many bits of the random oracle, and `pIdeal` is the mean over these. -/
theorem pIdeal_eq_mean (S : Simulator Q length) (D : HashDistinguisher Q Msg) :
    let accept (H : Hash Msg) := D.acceptance S.toParty H (hashQuery length H)
    ∃ s : Finset (Msg × ℕ), DependsOn accept s ∧ Integrable accept (randomOracle Msg) ∧
      pIdeal S D = (unif (s → Bit)).ex fun H => accept (Function.updateFinset 0 s H) :=
  (S.exists_bits D).imp fun s h => ⟨h, ReadsFinitely.integrable ⟨s, h⟩, integral_randomOracle h⟩

/-- The integral in `Composition`. -/
theorem integrable_success (game : HashDistinguisher Q Msg) {T : Finset (Msg × ℕ)} (B : Adversary Q (HashRegister T)) :
    Integrable (fun H => game.success (hashQuery length H) B (hashQuery length H T)) (randomOracle Msg) := by
  let Play (W : Type) := Op (HashRegister T) → ∀ (V : Type) [Fintype V],
    Distinguisher Q (fun _ : Unit => HashRegister T) (Q × V) → Ket (W × V) → ℝ
  have plays {W : Type} [Fintype W] (game : Distinguisher Q (HashRegister (Msg := Msg)) W) :
      ReadsFinitely fun H (O : Op (HashRegister T)) => game.playFrom (hashQuery length H) O := by
    induction game with
    | output b => exact ⟨∅, fun _ _ _ => rfl⟩
    | @measure W _ _ _ _ _ M _ next ih =>
      exact (ReadsFinitely.pi ih).map (β := Play W) fun p O V _ A ψ => ∑ i, p i O V A (applyFirst (M i) ψ)
    | @call W _ next ih =>
      exact ih.map (β := Play (Q × W)) fun p O _ _ A ψ => A.untilReply O (fun V _ A' χ => p O V A' (handOver χ)) (handOver ψ)
    | @hash W _ κ next ih =>
      exact ih.map₂ (γ := Play (HashRegister κ × W)) (readsFinitely_hashQuery length κ) fun p U O V _ A ψ => p O V A (applyQuery U ψ)
  exact ((plays game).map₂ (readsFinitely_hashQuery length T) fun p O => p O Unit B (ket ((), ()))).integrable

theorem readsFinitely_hashGate (d : ℕ∞) (w : ℕ) : ReadsFinitely (hashGate d · w) := by
  refine ⟨univ.image fun x : Word (w + 1) × Fin w => (unpad (List.ofFn x.1), x.2.val), fun H H' same => ?_⟩
  refine congrArg xorOracle (funext₂ fun x i => ?_)
  rw [same _ (mem_image_of_mem _ (mem_univ (Word.ofQubits x, i)))]

theorem readsFinitely_familyGate {ι : Type} [DecidableEq ι] (d : ι → ℕ∞) (a : ι × ℕ) : ReadsFinitely (familyGate d · a) := by
  obtain ⟨s, h⟩ := readsFinitely_hashGate (d a.1) a.2
  exact ⟨s.image fun x => ((a.1, x.1), x.2), fun _ _ same => h fun x hx => same _ (mem_image_of_mem _ hx)⟩

/-- The integral in `Composes`, for either of these kinds of gates. -/
theorem integrable_acceptance_circuits {N : Type} {F : N → Type} {O : Hash Msg → ∀ a, Op (F a → Bool)} (hO : ∀ a, ReadsFinitely (O · a))
    {m : ℕ} (game : HashDistinguisher (Fin m → Bool) Msg) (B : CircuitAdversary (Fin m) F) :
    Integrable (fun H => game.acceptance (B.party O) H (hashQuery length H)) (randomOracle Msg) := by
  have circuit (C : QOracleCircuit (gatesOn 2) F (Fin m ⊕ Fin B.qubits)) : ReadsFinitely fun H => C.op (O H) := by
    induction C with
    | nil => exact .const 1
    | cons g C ih => cases g with
      | gate g => exact ih.map (· * g.op)
      | query a w => exact ih.map₂ (hO a) (· * onWires w ·)
  have calls (t : ℕ) : ReadsFinitely ((B.party O).call · t) := (circuit (B.circuits.getD t [])).imp fun _ h _ _ same =>
    funext₂ fun _ _ => congrFun₂ (h same) _ _
  exact ((game.readsFinitely_probFrom calls length true 0).map (· _)).integrable

/-! ## Games -/

/-- The adversary that, `n` times, passes the message to its oracle and sends back the result. -/
def relay : ℕ → Adversary Q Q
  | 0 => .output false
  | n + 1 => .hash (R := fun _ : Unit => Q) () (.call (relay n))

/-- A challenger that plays against this adversary is a distinguisher that calls the oracle itself. -/
theorem success_relay {Kind : Type} {R : Kind → Type} [∀ κ, Fintype (R κ)] (answer : Φ → Z → Word b) (φ : Φ) (H : ∀ κ, Op (R κ))
    (game : Distinguisher (Z × Word b) R Unit) {n : ℕ} (calls : game.cost 1 (fun _ => 0) ≤ n) :
    game.success H (relay n) (standardOracle (answer φ)) = game.acceptance (.oracle answer) φ H := by
  suffices same : ∀ (W : Type) [Fintype W] (game : Distinguisher (Z × Word b) R W) (n t : ℕ) (ψ : Ket (W × Unit)),
      game.cost 1 (fun _ => 0) ≤ n →
      game.playFrom H (standardOracle (answer φ)) Unit (relay n) ψ = game.probFrom (.oracle answer) φ H true t ψ from
    same Unit game n 0 _ calls
  intro W _ game
  induction game with
  | output b => exact fun _ _ _ _ => rfl
  | measure M _ next ih =>
    refine fun n t ψ calls => sum_congr rfl fun i _ => ?_
    exact (ih i n t _ ((le_sup (f := fun i => (next i).cost 1 fun _ => 0) (mem_univ i)).trans calls)).trans
      (congrArg _ (funext fun x => (kronecker_one_mulVec (M i) ψ x).symm))
  | call next ih =>
    intro n t ψ (calls : 1 + next.cost 1 (fun _ => 0) ≤ n)
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine (ih n (t + 1) _ (by omega)).trans (congrArg (next.probFrom (.oracle answer) φ H true (t + 1)) (funext fun x => ?_))
    exact (kronecker_one_mulVec (standardOracle (answer φ)) (workSlice x.1.2 ψ) (x.1.1, x.2)).symm
  | hash κ next ih =>
    intro n t ψ (calls : 0 + next.cost 1 (fun _ => 0) ≤ n)
    refine (ih n t _ (by omega)).trans (congrArg (next.probFrom (.oracle answer) φ H true t) (funext fun x => ?_))
    exact (kronecker_one_mulVec (H κ) (workSlice x.1.2 ψ) (x.1.1, x.2)).symm

/-- The value of a game is not negative, as `SearchGames` asks. -/
theorem success_nonneg {F Kind : Type} [Fintype F] {R : Kind → Type} [∀ κ, Fintype (R κ)] (game : Distinguisher Q R Unit)
    (H : ∀ κ, Op (R κ)) (A : Adversary Q F) (O : Op F) : 0 ≤ game.success H A O := by
  have reply {W V : Type} [Fintype V] (A : Distinguisher Q (fun _ : Unit => F) V)
      {rest : ∀ (V : Type) [Fintype V], Distinguisher Q (fun _ : Unit => F) (Q × V) → Ket ((Q × V) × W) → ℝ}
      (h : ∀ (V : Type) [Fintype V] A ψ, 0 ≤ rest V A ψ) : ∀ ψ : Ket (V × W), 0 ≤ A.untilReply O rest ψ := by
    induction A with
    | output => exact fun _ => le_rfl
    | measure _ _ _ ih => exact fun _ => sum_nonneg fun i _ => ih i _
    | call _ _ => exact fun _ => h _ _ _
    | hash _ _ ih => exact fun _ => ih _
  suffices play : ∀ (W : Type) [Fintype W] (game : Distinguisher Q R W) (V : Type) [Fintype V] A ψ, 0 ≤ game.playFrom H O V A ψ from
    play _ game _ _ _
  intro W _ game
  induction game with
  | output => exact fun _ _ _ ψ => ite_nonneg (normSq_nonneg ψ) le_rfl
  | measure _ _ _ ih => exact fun _ _ _ _ => sum_nonneg fun i _ => ih i _ _ _
  | call _ ih => exact fun _ _ A _ => reply A (fun _ _ _ _ => ih _ _ _) _
  | hash _ _ ih => exact fun _ _ _ _ => ih _ _ _

/-! ## Padding -/

/-- The two usual padding rules are sponge-compliant. -/
theorem usual_padding {r : ℕ} (pos : 0 < r) : SpongeCompliant (pad10 r) ∧ SpongeCompliant (pad101 r) :=
  ⟨spongeCompliant_pad10 pos, spongeCompliant_pad101 pos⟩

/-- So is the padding of each function of SHA-3, with its suffix. -/
theorem sha3_padding (f : SHA3) : SpongeCompliant fun M => pad101 (1600 - f.capacity) (M ++ f.suffix) :=
  have plain := spongeCompliant_pad101 (r := 1600 - f.capacity) (by cases f <;> decide)
  ⟨fun _ => plain.ne_nil _, fun _ _ j e => List.append_cancel_right (plain.eq_of_append _ _ j e)⟩

/-- The gate counts apply to each function of SHA-3, ... -/
theorem sha3_usual (f : SHA3) : UsualPadding fun M => pad101 (1600 - f.capacity) (M ++ f.suffix) :=
  ⟨[], f.suffix, by cases f <;> decide, pad101 _, by simp, rfl⟩

/-- ... and to any of them together, since they are kept apart as `EfficientFamily` asks. -/
theorem sha3_apart (f g : SHA3) : 1600 - f.capacity = 1600 - g.capacity → f.suffix <:+ g.suffix → f = g := by
  cases f <;> cases g <;> decide

/-- These rules have the form that `Tightness` asks for. -/
theorem pad101_appends {r : ℕ} (s : List Bit) (short : s.length < r) :
    ∃ suffix : ℕ → List Bit, (∀ m, (suffix m).length ≤ 2 * r) ∧ ∀ M, pad101 r (M ++ s) = blocks r (M ++ suffix M.length) := by
  refine ⟨fun m => s ++ [1] ++ List.replicate ((r - (m + s.length + 2) % r) % r) 0 ++ [1], fun m => ?_, fun M => by simp [pad101]⟩
  have := Nat.mod_lt (r - (m + s.length + 2) % r) (Nat.zero_lt_of_lt short)
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- The rule 10*1 fills a block when it can, and begins another when it must. -/
theorem pad101_examples : (pad101 4 [0, 1]).map List.ofFn = [[0, 1, 1, 1]] ∧
    (pad101 4 [0, 1, 0]).map List.ofFn = [[0, 1, 0, 1], [0, 0, 0, 1]] := by decide

/-! ## Families, and iterated constructions -/

/-- cSHAKE beside SHA-3 in `EncodedFamily`: two members differ in prefixes of which neither begins the other, or in such suffixes. -/
theorem apart_of_affixes {ι : Type} (pre suf : ι → List Bit) (h : ∀ i j, pre i <+: pre j → suf i <:+ suf j ∨ suf j <:+ suf i → i = j)
    {i j : ι} {M M' : List Bit} (e : pre i ++ M ++ suf i = pre j ++ M' ++ suf j) : i = j ∧ M = M' := by
  have ends := List.suffix_or_suffix_of_suffix (List.suffix_append (pre i ++ M) (suf i)) ⟨_, e.symm⟩
  have starts := List.prefix_or_prefix_of_prefix ((List.prefix_append (pre i) M).trans (List.prefix_append _ (suf i)))
    ((List.prefix_append (pre j) M').trans ⟨_, e.symm⟩)
  obtain rfl : i = j := starts.elim (h i j · ends) fun start => (h j i start ends.symm).symm
  exact ⟨rfl, List.append_cancel_left (List.append_cancel_right e)⟩

/-- TurboSHAKE: after a string of bytes, a suffix of fewer than 8 bits can be read off. -/
theorem apart_of_bytes {M M' s s' : List Bit} (hM : 8 ∣ M.length) (hM' : 8 ∣ M'.length) (hs : s.length < 8) (hs' : s'.length < 8)
    (e : M ++ s = M' ++ s') : s = s' ∧ M = M' := by
  have := congrArg List.length e
  rw [List.length_append, List.length_append] at this
  exact (List.append_inj e (by omega)).symm

/-- Ascon-CXOF128 in `AsconFamily`: the constant, a block that gives the length of the customization string, and the padded string. -/
theorem customization_apart {r : ℕ} (pos : 0 < r) (k : Word r) (size : ℕ → Word r) {Z Z' : List Bit}
    (inj : size Z.length = size Z'.length → Z.length = Z'.length)
    (h : k :: size Z.length :: pad10 r Z <+: k :: size Z'.length :: pad10 r Z') : Z = Z' := by
  obtain ⟨same, rest⟩ := List.cons_prefix_cons.1 (List.cons_prefix_cons.1 h).2
  refine (spongeCompliant_pad10 pos).eq_of_append _ _ 0 ((rest.eq_of_length ?_).trans (List.append_nil _).symm)
  simp only [pad10, length_blocks, List.length_append, inj same]

/-- Merkle–Damgård on a small tree is an iterated construction, and without an outer part one query is enough. -/
theorem iterated_example {r c : ℕ} (iv : Word (r + c)) : ∃ C : Iterated Bool (Bool × Word (r + c)) r c,
    C.paths = {[false], [true], [false, true]} ∧ C.whole = {[true], [false, true]} ∧ (r = 0 → C.IgnoresOuter) := by
  refine ⟨⟨fun x i => x.2.bit (r + i), fun s m => (m, s), iv, _, _, fun _ _ _ => congrArg Prod.fst, fun _ _ _ => rfl, by decide, ?_,
    by decide⟩, rfl, rfl, fun zero s s' same => ?_⟩
  · rintro (_ | ⟨_ | _, _ | ⟨_, _ | _⟩⟩) m <;> simp
  · rw [show s = s' from funext fun i => same i (by omega)]

/-! ## What is not indifferentiable -/

/-- If two messages always have the same first bit, then two hash queries have the advantage 1/2 against every simulator. -/
theorem half_le_of_collision [Finite Φ] [Nonempty Φ] {answer : Φ → Z → Word b} {C : Mode Φ Msg} {c n L : ℕ}
    (h : Indifferentiable answer C c n) (msg : Bool → Msg) (inj : msg.Injective) (long : ∀ i, 0 < C.length (msg i))
    (cheap : ∀ i, C.evaluations (msg i, 1) ≤ L) (same : ∀ φ, C.hash φ (msg false, 0) = C.hash φ (msg true, 0)) :
    1 / 2 ≤ 15 * theta c (2 * L) := by
  obtain ⟨S, -, bounds⟩ := h
  obtain ⟨T, short, computes⟩ := ((Cryptography.HasQueries.query (R := Bit) false).pair (.query true)).map fun y => decide (y.1 = y.2)
  obtain ⟨D, cost, decides⟩ := Attack.exists_test (Z × Word b) C msg long cheap T 2 short
  have accepts (K) (P : Party K (Z × Word b)) (k H) :
      D.acceptance P k (hashQuery C.length H) = if H (msg false, 0) = H (msg true, 0) then 1 else 0 := by
    simp only [Distinguisher.acceptance, decides H K P k, computes, normSq_ket, decide_eq_true_eq]
  have real : pReal C (.oracle answer) D = 1 := by simp only [pReal, accepts, same, ite_true, Law.ex_const]
  have ideal : pIdeal S D ≤ 1 / 2 := by
    obtain ⟨s, finite⟩ := S.exists_bits D
    have inj' : (fun x : Unit × Bool => msg x.2).Injective := fun _ _ e => Prod.ext rfl (inj e)
    refine Attack.integral_le_of_plant inj' finite fun H => ?_
    simp only [accepts, Attack.plant_msg inj' _ H ((), false), Attack.plant_msg inj' _ H ((), true), ex_unif, sum_boole]
    rw [show #{G : Unit → Bool → Bit | G () false = G () true} = 2 by decide, show Fintype.card (Unit → Bool → Bit) = 4 by decide]
    norm_num
  linarith [(abs_le.1 (bounds _ D cost).2).2]

/-- Padding with zeros alone is not enough. -/
theorem not_indifferentiable_zero_padding {r c : ℕ} (wide : 2 ≤ r) (large : 40 ≤ c) (iv : Word (r + c)) (n : ℕ) :
    ¬Indifferentiable bothWays (permutationSponge iv (blocks r) ⊤) c n := fun h => by
  have one : (1 + r - 1) / r = 1 ∧ (2 + r - 1) / r = 1 := by constructor <;> exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have same : blocks r [1] = blocks r [1, 0] := by
    simp only [blocks, List.length_cons, List.length_nil, one]
    exact List.map_congr_left fun _ _ => funext fun _ => (getD_append_replicate [1] 1 _ 0).symm
  have cheap (M : List Bit) (one : (M.length + r - 1) / r = 1) : (permutationSponge iv (blocks r) ⊤).evaluations (M, 1) ≤ 1 := by
    simp only [sponge, length_blocks, one, Nat.sub_self, Nat.zero_div, le_refl]
  have half := half_le_of_collision (L := 1) h (fun i => if i then [1, 0] else [1]) (by decide) (fun _ => by simp [sponge])
    (fun i => by cases i; exacts [cheap [1] one.1, cheap [1, 0] one.2]) fun φ => by simp [sponge, same]
  have small : (15 * theta c 2) ^ 2 < (1 / 2) ^ 2 := by
    rw [mul_pow, theta_sq, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 40 ≤ 2 ^ c := pow_le_pow_right₀ one_le_two large
    norm_num at this ⊢
    linarith
  exact (pow_le_pow_left₀ (by norm_num) half 2).not_gt small

/-- Length extension: Merkle–Damgård fails if it neither chops its output nor pads. The simulator may make any number of queries, so it
fails only because it does not see those of the distinguisher. -/
theorem not_indifferentiable_length_extension {c : ℕ} (large : 18 ≤ c) (iv : Word c) (n : ℕ) :
    ¬Indifferentiable id (merkleDamgard iv (fun p : {p : List (Word (2 * c)) // p ≠ []} => p.val) c) c n := fun h => by
  have bits (s : Word c) : (fun i : Fin c => s.bit i) = s := funext fun i => dite_eq_left i.2
  have half := half_le_of_extension (L := 2) h (fun x : Word (2 * c) × Bool => ⟨x.1 :: if x.2 then [0] else [], List.cons_ne_nil _ _⟩)
    (fun ⟨_, b⟩ ⟨_, b'⟩ e => by cases b <;> cases b' <;> simpa using e) (by omega) (by simp [pow_mul]) (fun _ => le_rfl)
    (fun ⟨_, b⟩ => by cases b <;> simp [merkleDamgard]) (fun y => (0, y))
    fun φ v => (bits _).trans (congrArg (fun y => φ (0, y)) (bits (φ (v, iv))).symm)
  have small : (15 * theta c 5) ^ 2 < (1 / 2) ^ 2 := by
    rw [mul_pow, theta_sq, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 18 ≤ 2 ^ c := pow_le_pow_right₀ one_le_two large
    norm_num at this ⊢
    linarith
  exact (pow_le_pow_left₀ (by norm_num) half 2).not_gt small

/-- The bound of the main theorem fails if the capacity in it is raised by 96 bits, for every capacity up to the rate. -/
theorem not_indifferentiable_beyond {r c : ℕ} (pos : 0 < r) (small : c ≤ r) (iv : Word (r + c)) :
    ¬Indifferentiable bothWays (permutationSponge iv (pad101 r) ⊤) (c + 96) 3 := by
  obtain ⟨suffix, short, form⟩ := pad101_appends (r := r) [] pos
  rw [show pad101 r = fun M => blocks r (M ++ suffix M.length) from funext fun M => by rw [← form, List.append_nil]]
  rintro ⟨S, queries, bounds⟩
  obtain ⟨D, cost, wins⟩ := tightness r c iv suffix ⊤ 3 pos le_top (by norm_num) short
  have advantage := (wins S fun t _ => (queries t).1).trans ((le_abs_self _).trans (bounds _ D le_rfl).2)
  generalize D.cost 1 _ = q at cost advantage
  have cube : ((2 : ℝ) ^ (c / 3 : ℝ)) ^ 3 = 2 ^ c := by
    rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_natCast]; congr 1; push_cast; ring
  have one : (1 : ℝ) ≤ 2 ^ (c / 3 : ℝ) := Real.one_le_rpow one_le_two (by positivity)
  generalize (2 : ℝ) ^ (c / 3 : ℝ) = x at cost cube one
  have ratio : (c : ℝ) / r ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast small) (by positivity)
  have log : Real.log (2 * (3 : ℕ)) ^ 2 ≤ 5 ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)) 2
  have hq : (q : ℝ) + 4 ≤ 105 * 10 ^ 6 * x := calc
    _ ≤ 2 * 10 ^ 6 * (1 + 1) * (x + 5 ^ 2) + 4 := by refine add_le_add (cost.trans ?_) le_rfl; gcongr
    _ ≤ _ := by linarith
  have square := pow_le_pow_left₀ (by norm_num) advantage 2
  rw [mul_pow, theta_sq, ← mul_div_assoc, le_div_iff₀ (by positivity), pow_add 2 c, ← cube] at square
  have product : (q : ℝ) ^ 2 * (q + 4) ≤ (105 * 10 ^ 6 * x) ^ 2 * (105 * 10 ^ 6 * x) := by gcongr; linarith
  nlinarith [pow_pos (zero_lt_one.trans_le one) 3]

end QuantumSponge
