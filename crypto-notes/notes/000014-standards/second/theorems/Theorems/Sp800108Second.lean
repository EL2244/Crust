import Mathlib.Algebra.FreeMonoid.Basic
import Theorems.Basic
import Standards.Sp800108Second.Agree

/-! Section 4 of SP 800-108 as relations between strings, which the functions decide. -/
namespace Standards.Sp800108Second
open Finset

/-! ## Encodings -/

theorem Binary.bijective (e : Binary) : Function.Bijective e.weight :=
  Finite.surjective_iff_bijective.1 e.onto

/-- `[T]_2` is a numeral for `T` modulo `2 ^ length`. -/
theorem Binary.sum_digits (e : Binary) (T : ℕ) :
    ∑ j, (e.digits T)[j].toNat * 2 ^ (e.weight j).val = T % 2 ^ e.length := by
  have (n : ℕ) : ∑ k : Fin n, (T.testBit k).toNat * 2 ^ k.val = T % 2 ^ n := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih => simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, ih]; simp [Nat.mod_pow_succ, Nat.toNat_testBit, mul_comm]
  rw [← this, ← e.bijective.sum_comp fun k => (T.testBit k).toNat * 2 ^ k.val]
  simp [digits]

/-- The encoding is one-to-one on the numbers that fit, so that the counter values of counter mode differ. -/
theorem Binary.injOn_digits (e : Binary) : Set.InjOn e.digits (Set.Iio (2 ^ e.length)) := fun a ha b hb same => by
  rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb, ← sum_digits, ← sum_digits, same]

/-! ## The modes -/

variable {h : ℕ} (F : Bits → Option (Vector Bool h)) (t : Template)

/-- `y = PRF(K_IN, x)`. -/
def Maps (x y : Bits) : Prop := ∃ v, F x = some v ∧ v.toList = y

/-- `n = ⌈L / h⌉`. -/
def iterations (h L : ℕ) : ℕ := ⌈(L / h : ℚ)⌉₊

/-- `X` begins the product `K(1) ⋯ K(n)` in the free monoid on the bits, and has the length `L`. -/
def Begins {L : ℕ} (X : Vector Bool L) (K : ℕ → Bits) (n : ℕ) : Prop :=
  ∃ rest, FreeMonoid.ofList X.toList * rest = ((List.range' 1 n).map fun i => FreeMonoid.ofList (K i)).prod

def CounterMode (r : Counter) {L : ℕ} (K_OUT : Vector Bool L) : Prop :=
  iterations h L < 2 ^ r.length ∧ ∃ K : ℕ → Bits,
    (∀ i ∈ Icc 1 (iterations h L), Maps F (t.fill [] (r.digits i)) (K i)) ∧ Begins K_OUT K (iterations h L)

def FeedbackMode (r : Option Counter) (IV : Bits) {L : ℕ} (K_OUT : Vector Bool L) : Prop :=
  iterations h L < 2 ^ 32 ∧ ∃ K : ℕ → Bits, K 0 = IV ∧
    (∀ i ∈ Icc 1 (iterations h L), Maps F (t.fill (K (i - 1)) (optional r i)) (K i)) ∧ Begins K_OUT K (iterations h L)

def DoublePipelineMode (r : Option Counter) {L : ℕ} (K_OUT : Vector Bool L) : Prop :=
  iterations h L < 2 ^ 32 ∧ ∃ A K : ℕ → Bits, A 0 = t.fixed ∧
    (∀ i ∈ Icc 1 (iterations h L), Maps F (A (i - 1)) (A i) ∧ Maps F (t.fill (A i) (optional r i)) (K i)) ∧
    Begins K_OUT K (iterations h L)

theorem maps_iff {x y} : Maps F x y ↔ (F x).map (·.toList) = some y := Option.map_eq_some_iff.symm

theorem begins_iff {L : ℕ} (X : Vector Bool L) (K n) : Begins X K n ↔ X.toList = (concat K n).take L := by
  have : ((List.range' 1 n).map fun i => FreeMonoid.ofList (K i)).prod = FreeMonoid.ofList (concat K n) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range'_concat, ih, concat_succ, FreeMonoid.ofList_append, add_comm]
  rw [Begins, this]
  exact (Iff.rfl (a := X.toList <+: concat K n)).trans (by simp [List.prefix_iff_eq_take])

variable [NeZero h] {L : ℕ} {X : Vector Bool L}

theorem counterMode_iff (r) : counterMode F t r L = .ok X ↔ CounterMode F t r X := by
  have := Nat.two_pow_pos r.length
  simp only [counterMode, CounterMode, derive_eq_ok, leftmost_eq_some [], iterations, ← ceilDiv_eq, maps_iff,
    begins_iff, mem_Icc, Sequence.Has]
  refine and_congr (by omega) ⟨fun ⟨K, _, a, b⟩ => ⟨K, fun i c => a i c.1 c.2, b⟩, fun ⟨K, a, b⟩ => ?_⟩
  refine ⟨Function.update K 0 [], by simp, fun i c d => ?_, b.trans (congrArg _ (concat_congr fun i c _ => ?_))⟩
  · rw [Function.update_of_ne c.ne', a i ⟨c, d⟩]
  · rw [Function.update_of_ne c.ne']

theorem feedbackMode_iff (r IV) : feedbackMode F t r IV L = .ok X ↔ FeedbackMode F t r IV X := by
  simp only [feedbackMode, FeedbackMode, derive_eq_ok, leftmost_eq_some IV, iterations, ← ceilDiv_eq, maps_iff,
    begins_iff, mem_Icc]
  refine and_congr (by omega) (exists_congr fun K => and_congr_right ?_)
  rintro rfl
  simp only [orbit_has, and_imp]; rfl

theorem doublePipelineMode_iff (r) : doublePipelineMode F t r L = .ok X ↔ DoublePipelineMode F t r X := by
  simp only [doublePipelineMode, DoublePipelineMode, derive_eq_ok, leftmost_eq_some [], iterations, ← ceilDiv_eq,
    maps_iff, begins_iff, mem_Icc]
  refine and_congr (by omega) ⟨fun ⟨K, _, a, b⟩ => ?_, fun ⟨A, K, e, a, b⟩ => ?_⟩
  · let A (i : ℕ) : Bits := if c : 0 < i then (orbit (fun _ => F) t.fixed i c).elim [] (·.toList) else t.fixed
    have hA : (orbit (fun _ => F) (A 0)).Has (ceilDiv L h) A := fun i c d => by
      obtain ⟨_, e, -⟩ := Option.map_eq_some_iff.1 (a i c d)
      obtain ⟨_, e, -⟩ := Option.bind_eq_some_iff.1 e
      simp [A, c, e]
    refine ⟨A, K, rfl, fun i c => ⟨(orbit_has ..).1 hA i c.1 c.2, ?_⟩, b⟩
    obtain ⟨v, e, hv⟩ := Option.map_eq_some_iff.1 (hA i c.1 c.2)
    have := a i c.1 c.2
    simp only [show orbit (fun _ => F) t.fixed i c.1 = some v from e, Option.bind_some] at this
    rw [← hv, this]
  · have hA := (orbit_has (fun _ => F) _ A).2 fun i c d => (a i ⟨c, d⟩).1
    refine ⟨Function.update K 0 [], by simp, fun i c d => ?_, b.trans (congrArg _ (concat_congr fun i c _ => ?_))⟩
    · obtain ⟨v, e', hv⟩ := Option.map_eq_some_iff.1 (hA i c d)
      simp only [← e, e', Option.bind_some, hv, Function.update_of_ne c.ne', (a i ⟨c, d⟩).2]
    · rw [Function.update_of_ne c.ne']

/-- For `L ≤ h`, feedback mode with a counter and the empty `IV` is counter mode. -/
theorem feedbackMode_eq_counterMode (r : Counter) (hL : L ≤ h) :
    feedbackMode F t (some r) [] L = counterMode F t r L := by
  have n : ceilDiv L h ≤ 1 := ceilDiv_le (by omega)
  have : 2 ^ 1 ≤ 2 ^ r.length := Nat.pow_le_pow_right (by decide) r.range.1
  simp only [feedbackMode, counterMode, derive, show ¬ ceilDiv L h > 2 ^ 32 - 1 by omega,
    show ¬ ceilDiv L h > 2 ^ r.length - 1 by omega, leftmost]
  congr 4
  funext ⟨i, hi⟩
  obtain rfl : i = 0 := by omega
  rfl

/-! ## Keys -/

/-- `L` is at least the sum of the lengths of the keys. -/
theorem sum_le {L m : ℕ} (s : Fin m → Segment L) (apart : ∀ i j, i ≠ j → (s i).Apart (s j)) :
    ∑ i, ((s i).b - (s i).a) ≤ L := by
  have : ∑ i, ((s i).b - (s i).a) = #(univ.biUnion fun i => Ico (s i).a (s i).b) := by
    rw [card_biUnion]; · simp
    intro i _ j _ ne
    rcases apart i j ne with c | c <;> simp only [Function.onFun, disjoint_left, mem_Ico] <;> omega
  refine this ▸ (card_le_card fun x hx => ?_).trans (card_range L).le
  obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
  have := (s i).within
  simp only [mem_Ico, mem_range] at *; omega

end Standards.Sp800108Second
