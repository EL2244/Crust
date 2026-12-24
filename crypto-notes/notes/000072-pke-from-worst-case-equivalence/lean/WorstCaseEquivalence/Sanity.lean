import WorstCaseEquivalence.Circuits.Regimes
import WorstCaseEquivalence.Background.FieldArithmetic
import WorstCaseEquivalence.Background.Subspaces
import Shared.Complexity.Machines.Time
import Shared.Complexity.PermGroups.SmallIndex
import Shared.Algebra.Fields.Subfields

/-!
# Tests of the definitions

String isomorphism is decidable, inputs are short, fields in the range of the theorem exist, and large circuits solve the
problem and break the scheme, while tiny ones do not solve it. Without its errors, the scheme is broken in polynomial time.
The proofs of the theorems do not use this file.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Filter Real Scheme

variable {n : ℕ}

/-! ## Only the running time is assumed of Babai's algorithm -/

open Classical PermGroups in
/-- Trying all permutations decides string isomorphism in time polynomial in `ℓ ^ ℓ`. -/
theorem string_isomorphism_by_brute_force : PolyTimeIn (fun I : TwoStrings => I.1 ^ I.1) fun I => decide I.Isomorphic := by
  refine (polyTimeIn_pow_iff (by ptime) (by ptime)).2 ?_
  obtain ⟨T, hT, complete⟩ := PTime.exists_elements (e := paddedBy fun I : TwoStrings => I.1 ^ I.1) (V := fun I => Fin I.1)
    (C := fun _ => .univ) (by ptime) (fun _ => isCoset_univ)
    ((PTime.paddedBy_bound _).pbound.of_le fun I => by simpa [Fintype.card_perm] using Nat.factorial_le_pow I.1)
  have := Listed.of_list hT.sorted fun I g => mem_sorted.2 ((complete I g).2 trivial)
  have input := (PTime.paddedBy_self (T := fun I : TwoStrings => I.1 ^ I.1)).sigmaSnd
  have := input.fst
  have := input.snd.fst
  have := input.snd.snd
  polytime

/-! ## Randomized time is the usual notion -/

/-- With no extra time, `RandomizedTimeIn` is the shared library's probabilistic polynomial time. -/
theorem randomizedTimeIn_zero_iff {X : Type} [Coded X] {Y : X → Type} [∀ x, Coded (Y x)] (f : ∀ x, Law (Y x)) :
    RandomizedTimeIn (fun _ => 0) f ↔ Samplable f := Iff.rfl

/-! ## The problem is the usual one -/

theorem exists_isEquivalence_iff {F : Type} [Field F] (C C' : LinearCode F (Fin n)) :
    (∃ g, IsEquivalence C C' g) ↔ C.PermEquivalent C' := by
  constructor <;> exact fun ⟨g, h⟩ => ⟨g.symm, fun x => by simpa [Function.comp_def] using h (x ∘ g.symm)⟩

/-- Every code occurs in an instance. -/
theorem exists_ofGenerator_eq {F : Type} [Field F] (C : LinearCode F (Fin n)) :
    ∃ M : Matrix (Fin n) (Fin n) F, LinearCode.ofGenerator M = C := ⟨generatorMatrix C, span_generatorMatrix C⟩

/-- Every finite field can be given. -/
theorem exists_givenField_equiv (F : Type) [Field F] [Fintype F] : ∃ K : GivenField, Nonempty (K ≃+* F) := by
  obtain ⟨q, -, d, prime, card⟩ := FiniteField.card' (K := F)
  have := Fact.mk prime
  obtain ⟨f, monic, irreducible, degree⟩ := FiniteField.exists_irreducible (K := ZMod q) d.ne_zero
  have := Fact.mk irreducible
  let K : GivenField := ⟨q, f, monic⟩
  have := Fintype.ofInjective _ K.coefficients_injective
  exact ⟨K, ⟨FiniteField.ringEquivOfCardEq (by rw [card, ← degree, ← Nat.card_eq_fintype_card, K.card])⟩⟩

/-- The input of the machine in `Headline` is not padded: its length is polynomial in `n` and `log |K|`. -/
theorem exists_codeLength_le : ∃ c : ℕ, ∀ x : Σ (n : ℕ) (K : GivenField), TwoCodes K n,
    codeLength x ≤ (x.1 + Nat.log 2 (Nat.card x.2.1) + 2) ^ c := by
  obtain ⟨c, field⟩ := GivenField.exists_size_le
  let ℓ (x : Σ (n : ℕ) (K : GivenField), TwoCodes K n) := x.1 + Nat.log 2 (Nat.card x.2.1) + 2
  have self : PBound (fun x => enc (ℓ x)) ℓ := PTime.pbound PTree.self
  have all : PTime (fun x : Σ (n : ℕ) (K : GivenField), TwoCodes K n => enc (x.1, x.2.1)) fun x => (x.1, x.2.1) := PTree.self
  have matrices := Bounded.matrix (.fin all.fst) (.fin all.fst) (pfield_givenField all.snd).add.bounded
  obtain ⟨b, hb, le⟩ := matrices.prod matrices
  have short : PBound (fun x => enc (ℓ x)) fun x => (enc (x.1, x.2.1)).size := by
    refine ((self.pow c).add ((PBound.const 2).mul self)).of_le fun x => ?_
    have := (field x.2.1).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_left _ x.1) 2) c)
    show (enc x.1).size + (enc x.2.1).size + 1 ≤ _
    simp only [size_enc_nat, ℓ]
    omega
  refine PBound.exists_le_pow (n := ℓ) (((short.add (hb.pull_of_size id short)).add (.const 1)).of_le fun x => ?_)
    fun _ => Nat.le_add_left ..
  have := le x x.2.2
  rw [codeLength_eq]
  show (enc x.1).size + ((enc x.2.1).size + (enc x.2.2).size + 1) + 1 ≤ (enc x.1).size + (enc x.2.1).size + 1 + b x + 1
  omega

/-! ## There are fields in the range -/

theorem exists_givenField {N : ℕ} (pos : N ≠ 0) : ∃ K : GivenField, N < K.q ∧ logb 2 (Nat.card K) ≤ logb 2 (2 * N : ℕ) := by
  obtain ⟨q, prime, lower, upper⟩ := Nat.exists_prime_lt_and_le_two_mul N pos
  have := Fact.mk prime
  have := Fact.mk (Polynomial.irreducible_X (R := ZMod q))
  refine ⟨⟨q, .X, Polynomial.monic_X⟩, lower, ?_⟩
  rw [GivenField.card, Polynomial.natDegree_X, pow_one]
  exact logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 prime.pos) (Nat.cast_le.2 upper)

/-- Whatever `c₁` is, the range contains a prime field together with a polylogarithmic `s`. -/
theorem exists_inRange_polylog (c₁ : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ K, InRange 2 c₁ n K (logb 2 n ^ c₁) := by
  have size : ∀ᶠ n : ℕ in atTop, logb 2 (2 * n ^ (34 * n) : ℕ) ≤ n ^ 2 := by growth
  filter_upwards [inRange_polylog c₁ 0, size, eventually_gt_atTop 0] with n range size pos
  obtain ⟨K, huge, small⟩ := exists_givenField (pow_ne_zero (34 * n) pos.ne')
  exact ⟨K, range 2 K huge (small.trans size)⟩

/-- It also contains a prime field of polynomial size, together with any given fraction of `n`. -/
theorem exists_inRange_linear (c₁ : ℕ) {α : ℝ} (pos : 0 < α) (le : α ≤ 1) : ∃ power : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ K : GivenField, logb 2 (Nat.card K) ≤ logb 2 (2 * n ^ power : ℕ) ∧ InRange 1 c₁ n K (α * n) := by
  obtain ⟨power, range⟩ := inRange_linear c₁ pos le
  have size : ∀ᶠ n : ℕ in atTop, logb 2 (2 * n ^ power : ℕ) ≤ n ^ 1 := by growth
  refine ⟨power, ?_⟩
  filter_upwards [range, size, eventually_gt_atTop 0] with n range size pos
  obtain ⟨K, large, small⟩ := exists_givenField (pow_ne_zero power pos.ne')
  exact ⟨K, small, range 1 K large.le (small.trans size)⟩

/-! ## Hardness depends on the size -/

/-- A large enough circuit solves the problem. So a circuit's input does determine the codes. -/
theorem exists_not_hard (K : GivenField) (n : ℕ) : ∃ s, ¬Hard K n s := by
  have : Faithful K := ⟨fun _ _ h => GivenField.coefficients_injective (Faithful.inj h)⟩
  have := Fintype.ofInjective _ K.coefficients_injective
  have answers (I : TwoCodes K n) : ∃ answer, I.IsAnswer ⊤ answer := by
    by_cases h : ∃ g, IsEquivalence (.ofGenerator I.1) (.ofGenerator I.2) g
    exacts [⟨some h.choose, trivial, h.choose_spec⟩, ⟨none, fun g _ hg => h ⟨g, hg⟩⟩]
  choose solve correct using answers
  obtain ⟨S, circuit⟩ : ∃ S, HasCirc solve S := ⟨_, .table solve⟩
  refine ⟨S, not_not.2 ⟨_, (hasRandomCirc_pure circuit).mono (Nat.le_floor ?_), fun I => ?_⟩⟩
  · rw [rpow_natCast]
    exact_mod_cast S.lt_two_pow_self.le
  · classical
    rw [Law.pr_pure, ite_eq_left (correct I)]
    norm_num

/-- A circuit with `S` gates and one output reads at most `2 S + 1` input bits. -/
private theorem reads_few {X : Type} [Bits X] {f : X → F2} {S : ℕ} (h : HasCirc f S) :
    ∃ read : List (Idx X), read.length ≤ 2 * S + 1 ∧ ∀ x y, (∀ i ∈ read, bit i x = bit i y) → f x = f y := by
  obtain ⟨g, le, wires, gates, mem⟩ := hasCirc_F2.1 h
  suffices ∃ read : List (Idx X), read.length ≤ 2 * g ∧ ∀ f ∈ wires, ∃ own : List (Idx X), own.length ≤ 1 ∧
      ∀ x y, (∀ i ∈ read ++ own, bit i x = bit i y) → f x = f y by
    obtain ⟨read, few, all⟩ := this
    obtain ⟨own, one, depends⟩ := all f mem
    exact ⟨read ++ own, by rw [List.length_append]; omega, depends⟩
  clear le mem
  induction gates with
  | start =>
    refine ⟨[], le_rfl, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨[i], by simp⟩, ⟨[], by simp⟩]
  | gate op _ ha hb ih =>
    obtain ⟨read, few, all⟩ := ih
    obtain ⟨left, _, a⟩ := all _ ha
    obtain ⟨right, _, b⟩ := all _ hb
    refine ⟨read ++ left ++ right, by simp only [List.length_append]; omega, ?_⟩
    rintro f (rfl | old)
    · exact ⟨[], by simp, fun x y h => congrArg₂ op (a x y (by grind)) (b x y (by grind))⟩
    · exact (all f old).imp fun own h => ⟨h.1, fun x y same => h.2 x y fun i hi => same i (by grind)⟩

/-- The matrix whose only nonzero entry is a one at `p`. -/
def singleEntry (K : GivenField) (p : Fin n × Fin n) : Matrix (Fin n) (Fin n) K := .of fun i j => if (i, j) = p then 1 else 0

/-- The entry of the second matrix to which an input bit belongs. -/
def entryOf {K : GivenField} : Idx (TwoCodes K n) → Option (Fin n × Fin n)
  | .inr ⟨i, j, _⟩ => some (i, j)
  | _ => none

theorem bit_singleEntry {K : GivenField} {p : Fin n × Fin n} {i : Idx (TwoCodes K n)} (h : entryOf i ≠ some p) :
    bit i ((0, 0) : TwoCodes K n) = bit i ((0, singleEntry K p) : TwoCodes K n) := by
  obtain _ | ⟨i, j, b⟩ := i
  · rfl
  · exact congrArg (bit b) (ite_eq_right fun e => h (congrArg some e)).symm

theorem eq_none_iff_bit (o : Option (Perm (Fin n))) : o = none ↔ bit (α := Option (Perm (Fin n))) (Sum.inl ()) o = 0 := by
  cases o
  exacts [iff_of_true rfl rfl, iff_of_false (by simp) one_ne_zero]

/-- A solver has to tell the zero matrix from one with a single nonzero entry. -/
theorem not_solves_of_blind {K : GivenField} {solver : TwoCodes K n → Law (Option (Perm (Fin n)))} {p : Fin n × Fin n}
    (blind : (solver (0, 0)).pr (· = none) = (solver (0, singleEntry K p)).pr (· = none)) : ¬SolvesEveryInstance solver := by
  intro solves
  have yes : 2 / 3 ≤ (solver (0, 0)).pr (¬· = none) := by
    refine (solves _).trans (Law.pr_mono _ ?_)
    rintro _ h rfl
    exact h 1 (Subgroup.mem_top 1) (isEquivalence_iff.2 (one_smul ..))
  have no : 2 / 3 ≤ (solver (0, singleEntry K p)).pr (· = none) := by
    refine (solves _).trans (Law.pr_mono _ fun o h => Option.eq_none_iff_forall_ne_some.2 ?_)
    rintro g rfl
    have row := (h.2 (singleEntry K p p.1)).2 (Submodule.subset_span ⟨_, rfl⟩)
    rw [LinearCode.ofGenerator, Submodule.span_eq_bot.2 (by rintro _ ⟨_, rfl⟩; rfl), Submodule.mem_bot] at row
    simpa [singleEntry] using congrFun row (g.symm p.2)
  rw [Law.pr_not] at yes
  linarith

theorem exists_entry_notMem {read : List (Fin n × Fin n)} (few : read.length < n ^ 2) : ∃ p, p ∉ read := by
  classical
  obtain ⟨p, -, unread⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := read.toFinset) (t := .univ)
    ((List.toFinset_card_le _).trans_lt (by simpa [sq] using few))
  exact ⟨p, fun h => unread (List.mem_toFinset.2 h)⟩

/-- A circuit that is too small to read a generator matrix does not solve the problem. So `Hard` can be true. -/
theorem hard_of_small (K : GivenField) {s : ℝ} (small : 2 * ⌊(2 : ℝ) ^ s⌋₊ + 1 < n ^ 2) : Hard K n s := by
  classical
  rintro ⟨solver, ⟨r, -, run, circuit, eq⟩, solves⟩
  obtain ⟨read, few, depends⟩ := reads_few (circuit.localCirc (Sum.inl ()))
  let entry : Idx (TwoCodes K n × Str r) → Option (Fin n × Fin n) := Sum.elim entryOf fun _ => none
  obtain ⟨p, unread⟩ := exists_entry_notMem (read := read.filterMap entry)
    ((List.length_filterMap_le ..).trans_lt (few.trans_lt small))
  refine not_solves_of_blind (p := p) ?_ solves
  simp only [eq, pr_law, eq_none_iff_bit]
  refine Law.pr_congr _ fun ρ => Eq.congr_left (depends ((0, 0), ρ) ((0, singleEntry K p), ρ) ?_)
  rintro (i | _) mem
  · exact bit_singleEntry fun h => unread (List.mem_filterMap.2 ⟨_, mem, h⟩)
  · rfl

/-! ## So does security -/

/-- The public key and the ciphertext determine whether the message is all zeros or all ones. -/
theorem exists_decryptor (pos : 0 < n) : ∃ D : PublicKey n × Ciphertext n → F2,
    ∀ keys ∈ (scheme n).gen.support, ∀ b, ∀ c ∈ ((scheme n).enc keys.1 fun _ => b).support, D (keys.1, c) = b := by
  choose! secret fits using fun pk (h : ∃ sk, (pk, sk) ∈ (scheme n).gen.support) => h
  refine ⟨fun v => ((scheme n).dec (secret v.1) v.2).elim 0 (· ⟨0, pos⟩), fun keys real b c hc => ?_⟩
  have correct := Law.pr_eq_zero_iff.1 ((Law.ex_eq_zero_iff _ fun _ => Law.pr_nonneg ..).1
    ((scheme_is_correct n fun _ => b).antisymm (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)) _ (fits _ ⟨keys.2, real⟩)) c hc
  exact congrArg (Option.elim · 0 (· ⟨0, pos⟩)) (not_not.1 correct)

/-- A large enough circuit breaks the scheme: it finds some secret key that fits, and decrypts. -/
theorem exists_not_secure (pos : 0 < n) : ∃ s, ¬Secure n s := by
  obtain ⟨D, decrypts⟩ := exists_decryptor pos
  have right (b : F2) : ∀ v ∈ ((scheme n).view fun _ _ => b).support, D v = b := by
    simp only [Encryption.view, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨keys, real, c, hc, rfl⟩
    exact decrypts keys real b c hc
  have one : ((scheme n).view fun _ => 1).pr (D · = 1) = 1 := Law.pr_eq_one_iff.2 (right 1)
  have zero : ((scheme n).view fun _ => 0).pr (D · = 1) = 0 := Law.pr_eq_zero_iff.2 fun v h => (right 0 v h).trans_ne zero_ne_one
  obtain ⟨S, circuit⟩ : ∃ S, HasCirc D S := ⟨_, .table D⟩
  have large : (2 * S + 2 : ℝ) < 2 ^ ((2 * S + 2 : ℕ) : ℝ) := by rw [rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
  refine ⟨(2 * S + 2 : ℕ), fun secure => ?_⟩
  have := secure.cpa (S := S) (by linarith) _ _ (IsProj.const 1).hasCirc (IsProj.const 0).hasCirc D circuit
  rw [one, zero, sub_zero, abs_one, rpow_neg two_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at this
  linarith

/-- Any polynomial-time function of the key and the ciphertext is the guess of an attacker that runs in polynomial time. Its two
messages are all zeros and all ones. -/
theorem Attacker.exists_of_efficient {D : ∀ n, PublicKey n × Ciphertext n → F2} (fast : Efficient D) :
    ∃ A : ∀ n, Attacker n, (PPT fun n => (A n).choose) ∧ (PPT fun n => (A n).guess) ∧ ∀ n E, (A n).success E =
      E.gen.ex fun keys => (unif F2).ex fun b => (E.enc keys.1 fun _ => b).pr fun c => D n (keys.1, c) = b := by
  classical
  obtain ⟨W⟩ := exists_writing (X := PublicKey) (by ptime)
  obtain ⟨F, hF, eq⟩ := (W.readable.prod (Readable.id (X := Ciphertext))).extend_bit fast
  have hW := W.ptime_write
  refine ⟨fun n => ⟨W.length n, fun pk => .pure (fun b _ => b, W.write n pk), fun p => .pure (F n p)⟩, by efficient,
    by efficient [hF.call], fun n E => Law.ex_congr _ fun (pk, _) => Law.ex_congr _ fun b => ?_⟩
  rw [Law.ex_pure, Law.pr_eq]
  exact Law.ex_congr _ fun c => (Law.pr_pure ..).trans (by rw [eq n (pk, c)])

/-- The scheme with the errors set to zero. -/
def withoutErrors (n : ℕ) : Algorithms n :=
  { scheme n with enc := fun _ μ => .pure (0, fun i => ((Q n / 2 * (μ i).val : ℕ) : ZMod (Q n))) }

/-- Without the errors, an attacker that runs in polynomial time always wins. -/
theorem exists_attacker_withoutErrors : ∃ A : ∀ n, Attacker n, (PPT fun n => (A n).choose) ∧ (PPT fun n => (A n).guess) ∧
    ∀ n, 0 < n → (A n).success (withoutErrors n) = 1 := by
  classical
  obtain ⟨A, choose, guess, success⟩ :=
    Attacker.exists_of_efficient (D := fun n v => if ∀ i, v.2.2 i = 0 then 0 else 1) (by efficient)
  refine ⟨A, choose, guess, fun n pos => (success n _).trans ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  have half : ((Q n / 2 : ℕ) : ZMod (Q n)) ≠ 0 := by
    have := lt_Q n
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have wins (pk : PublicKey n) (b : F2) :
      (((withoutErrors n).enc pk fun _ => b).pr fun c => (if ∀ i, c.2 i = 0 then 0 else 1) = b) = 1 := by
    refine (Law.pr_pure ..).trans (ite_eq_left ?_)
    obtain rfl | rfl := (by decide : ∀ b : F2, b = 0 ∨ b = 1) b
    · simp
    · simpa [ZMod.val_one] using half
  simp only [wins, Law.ex_const]

open Shared.Quantum in
/-- The success of a quantum attacker is a probability. -/
theorem QuantumAttacker.success_mem {gates : Set QGate} (A : QuantumAttacker gates n) (unitary : UnitaryGates gates)
    (start : IsState A.start) : A.success (scheme n) ∈ Set.Icc 0 1 := by
  rw [← A.success_behavior unitary start]
  exact ⟨Law.const_le_ex _ fun _ => Law.const_le_ex _ fun _ => (Behavior.wins_mem ..).1,
    Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => (Behavior.wins_mem ..).2⟩

end WorstCaseEquivalence
