import LongSecrets.Statements
import LongSecrets.Linear.Equivalence
import LongSecrets.Linear.Shamir
/-!
# From CDS protocols to multislices (Sections 2 and 6)

The roll call serves the sets of one size, with margin `0`. The main step, `leaveOneOut`, adds one to the margin of any multilinear
scheme. (`AnyScheme` does the same for schemes of any form.) One scheme for each size in doubt, with enough margin to be safe from
the other sizes, then realizes a multislice.
-/
noncomputable section
namespace LongSecrets
open Finset LinearScheme
variable {F : Type} [Field F] [Finite F] {n L c j v : ℕ} {Γ : AccessStructure n} {P : Finset (Fin n)}

/-! ## Margins in terms of linear algebra -/

/-- `σ` is a scheme among the parties in `P` for the sets of size `j`, with margin `v`. -/
structure LinearScheme.HasMargin (σ : LinearScheme F L (Fin n)) (Γ : AccessStructure n) (P : Finset (Fin n)) (j v : ℕ) : Prop where
  others : ∀ i ∉ P, σ.size i = 0
  reveals : ∀ A ⊆ P, A ∈ Γ → #A = j → σ.Reveals A
  hides : ∀ B ⊆ P, B ∉ Γ → #B ≤ j + v → σ.Hides B

omit [Finite F] in
/-- Members outside `P` are of no use to a set. -/
theorem LinearScheme.HasMargin.hides_of_inter {σ : LinearScheme F L (Fin n)} (h : σ.HasMargin Γ P j v) {B : Finset (Fin n)}
    (unauthorized : B ∉ Γ) (few : #(B ∩ P) ≤ j + v) : σ.Hides B := fun s =>
  (h.hides _ inter_subset_right (fun h => unauthorized (Γ.isUpperSet inter_subset_left h)) few s).imp fun r zero i hi => by
    by_cases hP : i ∈ P
    exacts [zero i (mem_inter.2 ⟨hi, hP⟩), (Module.finrank_zero_iff.1 (h.others i hP)).elim _ _]

theorem hasMarginScheme_iff {c : ℝ} : HasMarginScheme F Γ P j v L c ↔
    L ≠ 0 ∧ 0 ≤ c ∧ ∃ σ : LinearScheme F L (Fin n), σ.HasMargin Γ P j v ∧ ∀ i, σ.size i ≤ c * L :=
  exists_multilinear_iff fun σ hL => by
    constructor <;> refine fun ⟨others, reveals, hides⟩ => ⟨fun i hi => ?_, ?_, ?_⟩
    · exact (Module.finrank_zero_iff (M := σ.Share i)).2 (others i hi)
    · simpa only [reconstructs_iff] using reveals
    · simpa only [privateFor_iff] using hides
    · exact (Module.finrank_zero_iff (M := σ.Share i)).1 (others i hi)
    · simpa only [reconstructs_iff] using reveals
    · simpa only [privateFor_iff] using hides

/-! ## A larger set leaves fewer parties out -/

/-- Split the secret into one piece for each party in `P`, so that `|P| - j` pieces are needed. Share piece `i` with `σ i`, which will
be a scheme among the parties other than `i`. -/
def leaveOneOut (P : Finset (Fin n)) (j : ℕ) (σ : P → LinearScheme F L (Fin n)) : LinearScheme F L (Fin n) :=
  (shamir F L univ (#P - j)).compose σ

/-- **The step adds one to the margin.** -/
theorem hasMargin_leaveOneOut (room : n < Nat.card F ^ L) (hL : L ≠ 0) (hj : j < #P) {σ : P → LinearScheme F L (Fin n)}
    (hσ : ∀ i, (σ i).HasMargin Γ (P.erase i) j v) : (leaveOneOut P j σ).HasMargin Γ P j (v + 1) := by
  replace room : Fintype.card P < Nat.card F ^ L := lt_of_le_of_lt (by simpa using card_le_univ P) room
  have left_out {A} (hA : A ⊆ P) : #{i : P | i.1 ∉ A} = #P - #A := by
    rw [← card_sdiff_of_subset hA, ← card_map (.subtype _)]
    exact congrArg card (by ext; simp [and_comm])
  refine ⟨fun p hp => ?_, fun A hAP authorized size => ?_, fun B hBP unauthorized size => ?_⟩
  · exact (size_compose p).trans (sum_eq_zero fun i _ => (hσ i).others p (by simp [hp]))
  · -- An authorized set of size `j` recovers the pieces of the parties that it leaves out, which are just enough.
    have enough : #P - j ≤ #(({i : P | i.1 ∉ A} : Finset P) ∩ univ) := by rw [inter_univ, left_out hAP, size]
    exact (reveals_shamir room (by omega) enough).compose (size_shamir_le hL) fun i hi =>
      (hσ i).reveals A (subset_erase.2 ⟨hAP, (mem_filter.1 hi).2⟩) authorized size
  by_cases small : #B ≤ j + v
  · exact (hides_empty _).compose fun i _ => (hσ i).hides_of_inter unauthorized ((card_le_card inter_subset_left).trans small)
  · -- A larger set may learn the pieces of the parties that it leaves out, but it leaves out too few.
    have too_few : #(({i : P | i.1 ∉ B} : Finset P) ∩ univ) < #P - j := by rw [inter_univ, left_out hBP]; omega
    refine (hides_shamir room too_few).compose fun i hi => (hσ i).hides_of_inter unauthorized ?_
    -- For the piece of one of its own members, the set is one party short, and so within the old margin.
    rw [inter_erase, inter_eq_left.2 hBP, card_erase_of_mem (by simpa using hi)]
    omega

/-- **The step of Section 2.3,** for multilinear schemes, with its cost. -/
theorem margin_step : MarginStep := by
  intro F _ _ n L c Γ P j v room hj h
  choose hL hc σ margin size using fun i : P => hasMarginScheme_iff.1 (h i i.2)
  obtain ⟨i⟩ : Nonempty P := (card_pos.1 (by omega)).to_subtype
  refine hasMarginScheme_iff.2 ⟨hL i, mul_nonneg n.cast_nonneg (hc i), _, hasMargin_leaveOneOut room (hL i) hj margin, fun p => ?_⟩
  rw [leaveOneOut, size_compose, Nat.cast_sum, mul_assoc, ← nsmul_eq_mul]
  exact (sum_le_card_nsmul _ _ _ fun i _ => size i p).trans
    (nsmul_le_nsmul_left (mul_nonneg (hc i) L.cast_nonneg) (by simpa using card_le_univ P))

/-! ## One size: a roll call -/

variable (π : LinearProtocol F L fun _ : Fin n => Bool)

/-- The pieces `(i, true)` and `(i, false)` are the messages "present" and "absent" of server `i`. -/
def messages : LinearScheme F L (Fin n × Bool) where
  Coins := π.Coins
  Share p := π.Message p.1
  share p := π.encode p.1 p.2

/-- Party `i` keeps its "present" message. Its "absent" message goes to any `j` of the others. Keeping a message is written as
sharing it among one party with threshold `1`. A message is shared as one element of the extension of degree `c L`, where the paper
shares `c` elements of the extension of degree `L`. -/
def handOut (c : ℕ) (P : Finset (Fin n)) (j : ℕ) : LinearScheme F L (Fin n) :=
  (messages π).compose fun
    | (i, true) => shamir F (c * L) (P ∩ {i}) 1
    | (i, false) => shamir F (c * L) (P.erase i) j

/-- The roll call, applied to the secret masked by a value that any `j` parties recover. -/
def rollCall (c : ℕ) (P : Finset (Fin n)) (j : ℕ) : LinearScheme F L (Fin n) :=
  (mask F L).compose fun
    | true => shamir F L P j
    | false => handOut π c P j

/-- The hypotheses of Theorem 6.1: `π` is a protocol for `f_Γ` with ratio at most `c`, and the secret is long enough for Shamir's
scheme. -/
structure Suitable (Γ : AccessStructure n) (c : ℕ) : Prop where
  isFor : π.IsFor Γ.predicate
  size_le : ∀ i, π.size i ≤ c * L
  ratio_ne : c ≠ 0
  length_ne : L ≠ 0
  room : n < Nat.card F ^ L

variable {π}

theorem size_rollCall (h : Suitable π Γ c) (p : Fin n) : (rollCall π c P j).size p ≤ (n * c + 1) * L := by
  have : (handOut π c P j).size p ≤ n * (c * L) := by
    rw [handOut, size_compose, Fintype.sum_prod_type]
    refine (sum_le_card_nsmul _ _ (c * L) fun i _ => ?_).trans_eq (by simp)
    simp only [Fintype.sum_bool, size_shamir (mul_ne_zero h.ratio_ne h.length_ne)]
    grind
  rw [rollCall, size_compose, Fintype.sum_bool]
  linarith [size_shamir_le (F := F) (P := P) (t := j) h.length_ne p]

/-- **The roll call has margin `0`.** A set of size `j` gets exactly the messages that describe it. -/
theorem hasMargin_rollCall (h : Suitable π Γ c) (hj : 1 ≤ j) : (rollCall π c P j).HasMargin Γ P j 0 := by
  have room : Fintype.card (Fin n) < Nat.card F ^ L := by simpa using h.room
  have room' := room.trans_le (Nat.pow_le_pow_right Nat.card_pos (Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero h.ratio_ne)))
  let describing (A : Finset (Fin n)) : Finset (Fin n × Bool) := {p | p.2 = decide (p.1 ∈ A)}
  have predicate (A : Finset (Fin n)) : Γ.predicate (· ∈ A) = true ↔ A ∈ Γ.authorized := by simp [AccessStructure.predicate]
  refine ⟨fun p hp => ?_, fun A hAP authorized size => ?_, fun B hBP unauthorized size => ?_⟩
  · simp [rollCall, handOut, size_compose, size_shamir, h.length_ne, h.ratio_ne, hp]
  · have disclosed : (messages π).Reveals (describing A) := fun s r zero =>
      h.isFor.reveals _ ((predicate A).2 authorized) s r fun i => zero (i, i ∈ A) (by simp [describing])
    refine reveals_mask.compose size_mask fun
      | true, _ => reveals_shamir room hj (by rw [inter_eq_left.2 hAP, size])
      | false, _ => disclosed.compose (fun p => h.size_le p.1) ?_
    rintro ⟨i, _ | _⟩ hi
    · have absent : i ∉ A := by simpa [describing] using hi
      exact reveals_shamir room' hj (by rw [inter_eq_left.2 (subset_erase.2 ⟨hAP, absent⟩), size])
    · have present : i ∈ A := by simpa [describing] using hi
      exact reveals_shamir room' le_rfl (card_pos.2 ⟨i, by simp [present, hAP present]⟩)
  have inside : B ∩ P = B := inter_eq_left.2 hBP
  by_cases small : #B < j
  · exact (hides_mask false).compose fun | true, _ => hides_shamir room (by rwa [inside])
  have undisclosed : (messages π).Hides (describing B) := fun s =>
    (h.isFor.hides _ (Bool.eq_false_iff.2 (mt (predicate _).1 unauthorized)) s).imp fun r zero ⟨i, b⟩ hi => by
      obtain rfl : b = decide (i ∈ B) := (mem_filter.1 hi).2
      exact zero i
  refine (hides_mask true).compose fun | false, _ => undisclosed.compose ?_
  rintro ⟨i, _ | _⟩ hi
  · have present : i ∈ B := by simpa [describing] using hi
    exact hides_shamir room' (by rw [inter_erase, inside, card_erase_of_mem present]; omega)
  · have absent : i ∉ B := by simpa [describing] using hi
    exact hides_shamir room' (by rw [← inter_assoc, inside, inter_singleton_of_notMem absent]; exact Nat.one_pos)

/-! ## Any margin (Lemma 6.2) -/

/-- **Lemma 6.2.** Apply the step `v` times to the roll call. -/
theorem scheme_with_margin : SchemeWithMargin := by
  intro F _ _ n c L Γ _ hc room protocol P j v hj hP
  induction v generalizing P with
  | zero =>
    obtain ⟨hL, -, π, isFor, size⟩ := hasProtocol_iff.1 protocol
    have h : Suitable π Γ c := ⟨isFor, fun i => mod_cast size i, by omega, hL, room⟩
    rw [pow_zero, one_mul]
    exact hasMarginScheme_iff.2 ⟨hL, by positivity, _, hasMargin_rollCall h hj, fun p => mod_cast size_rollCall h p⟩
  | succ v ih =>
    rw [pow_succ', mul_assoc]
    exact margin_step F n L _ Γ P j v room (by omega) fun i hi => ih _ (by rw [card_erase_of_mem hi]; omega)

/-! ## The whole scheme (Theorem 6.1) -/

/-- Share the secret with each `σ v`, which will serve the size `b - v` with margin `v`, and once more with threshold `b + 1`. -/
def wholeScheme {d : ℕ} (σ : Fin d → LinearScheme F L (Fin n)) (b : ℕ) : LinearScheme F L (Fin n) :=
  (copies F L (Option (Fin d))).compose fun
    | some v => σ v
    | none => shamir F L univ (b + 1)

/-- An authorized set uses the scheme for its own size, and an unauthorized set is within every margin. -/
theorem realizes_wholeScheme (room : n < Nat.card F ^ L) {a b : ℕ} (hΓ : Γ.IsMultislice a b)
    {σ : Fin (b - a + 1) → LinearScheme F L (Fin n)} (margin : ∀ v, (σ v).HasMargin Γ univ (b - v) v) :
    (wholeScheme σ b).Realizes Γ := by
  replace room : Fintype.card (Fin n) < Nat.card F ^ L := by rwa [Fintype.card_fin]
  have := hΓ.range
  constructor
  · intro A authorized
    by_cases large : b < #A
    · exact (reveals_copies none).compose size_copies (by simpa using reveals_shamir room (by omega) (by simpa using large))
    have : a ≤ #A := not_lt.1 fun small => hΓ.small A small authorized
    let v : Fin (b - a + 1) := ⟨b - #A, by omega⟩
    exact (reveals_copies (some v)).compose size_copies
      (by simpa using (margin v).reveals A (subset_univ A) authorized (by simp only [v]; omega))
  · intro B unauthorized
    have : #B ≤ b := not_lt.1 fun large => unauthorized (hΓ.large B large)
    exact (hides_empty _).compose fun
      | some v, _ => (margin v).hides B (subset_univ B) unauthorized (by omega)
      | none, _ => hides_shamir room (by rw [inter_univ]; omega)

/-- **Theorem 6.1.** -/
theorem multislice_from_protocol : MultisliceFromProtocol := by
  intro F _ _ n c L Γ hn hc room protocol a b hΓ
  have := hΓ.range
  choose hL _ σ margin size using fun v : Fin (b - a + 1) => hasMarginScheme_iff.1 <|
    scheme_with_margin F n c L Γ hn hc room protocol univ (b - v) v (by omega) (by simp; omega)
  refine hasScheme_iff.2 ⟨hL 0, by positivity, _, realizes_wholeScheme room hΓ margin, fun p => ?_⟩
  have geometric (d) : ∑ v ∈ range (d + 1), n ^ v ≤ 2 * n ^ d := by
    linarith [sum_range_succ (n ^ ·) d, Nat.geomSum_lt (s := range d) hn fun _ => mem_range.1]
  norm_cast at size ⊢
  rw [wholeScheme, size_compose, Fintype.sum_option, add_mul _ 1, one_mul, add_comm]
  refine add_le_add ((sum_le_sum fun v _ => size v p).trans ?_) (size_shamir_le (hL 0) p)
  rw [← sum_mul, ← sum_mul, ← sum_range (n ^ ·)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (geometric _))

end LongSecrets
