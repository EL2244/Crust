import Shared.Complexity.DataMovement.Comparison
import Shared.Complexity.DataMovement.Peeling

/-!
# Finding the median with a linear number of gates

Counting marks takes a linear number of gates. The key of a given rank is then found by binary search, one digit and one count
at a time. Each key remembers how it compares with the digits found so far, so it is read only once.
-/

noncomputable section
namespace Complexity
open Finset

theorem marks_fin_succ {n : ℕ} (m : Fin (n + 1) → Bool) : marks m = (m 0).toNat + marks fun i : Fin n => m i.succ := by
  rw [marks_eq_sum, marks_eq_sum, Fin.sum_univ_succ]
  cases m 0 <;> rfl

theorem marks_fin_add {n n' : ℕ} (m : Fin (n + n') → Bool) :
    marks m = (marks fun i => m (Fin.castAdd n' i)) + marks fun i => m (Fin.natAdd n i) := by
  simp only [marks_eq_sum, Fin.sum_univ_add]

/-- A chain of full adders turns `2n` bits and a constant bit into their parity and `n` carries. -/
theorem exists_carries (c : Bool) (n : ℕ) : ∃ f : (Fin n → Bool) × (Fin n → Bool) → Bool × (Fin n → Bool),
    HasCirc f (56 * n) ∧ ∀ x, marks x.1 + marks x.2 + c.toNat = (f x).1.toNat + 2 * marks (f x).2 := by
  induction n with
  | zero => exact ⟨fun x => (c, x.1), IsProj.hasCirc (by fun_prop), fun x => by simp [marks_eq_sum]⟩
  | succ n ih =>
    obtain ⟨f, circuit, sum⟩ := ih
    obtain ⟨adder, adds⟩ : ∃ adder : Bool × Bool × Bool → Bool × Bool,
        ∀ a b c, a.toNat + b.toNat + c.toNat = (adder (a, b, c)).1.toNat + 2 * (adder (a, b, c)).2.toNat :=
      ⟨fun (a, b, c) => (a ^^ b ^^ c, a && b || a && c || b && c), by decide⟩
    have rest := circuit.comp_proj (f := fun x : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) =>
      (fun i => x.1 i.succ, fun i => x.2 i.succ)) (by fun_prop)
    have last := ((HasCirc.table adder).comp_proj
      (f := fun z : ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)) × Bool × (Fin n → Bool) => (z.1.1 0, z.1.2 0, z.2.1))
      (by fun_prop)).share
      (g := fun z => (z.2.1, (Fin.cons z.2.2 z.1.2.2 : Fin (n + 1) → Bool))) (t := 0) (IsProj.hasCirc (by fun_prop))
    refine ⟨_, (rest.share last).mono (by simp; omega), fun x => ?_⟩
    have := sum (fun i => x.1 i.succ, fun i => x.2 i.succ)
    have := adds (x.1 0) (x.2 0) (f (fun i => x.1 i.succ, fun i => x.2 i.succ)).1
    simp only [marks_fin_succ, Fin.cons_zero, Fin.cons_succ]
    eta_reduce
    grind

/-- **Threshold functions have circuits of linear size.** -/
theorem hasCirc_le_marks (r h : ℕ) : HasCirc (fun m : Fin (2 ^ r) → Bool => decide (h ≤ marks m)) (56 * 2 ^ r) := by
  induction r generalizing h with
  | zero => exact (HasCirc.table _).mono (by simp)
  | succ r ih =>
    rw [Nat.two_pow_succ]
    obtain ⟨c, parity⟩ : ∃ c : Bool, c.toNat = h % 2 := by
      rcases Nat.mod_two_eq_zero_or_one h with h | h
      exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]
    obtain ⟨f, circuit, sum⟩ := exists_carries c (2 ^ r)
    let halves (m : Fin (2 ^ r + 2 ^ r) → Bool) := (fun i => m (Fin.castAdd (2 ^ r) i), fun i => m (Fin.natAdd (2 ^ r) i))
    refine ((((ih ((h + 1) / 2)).comp_proj IsProj.id.snd).comp (circuit.comp_proj (f := halves) (by fun_prop))).congr
      fun m => decide_eq_decide.2 ?_).mono (by omega)
    have total : marks m = marks (halves m).1 + marks (halves m).2 := marks_fin_add m
    have := sum (halves m)
    have := Bool.toNat_le (f (halves m)).1
    omega

variable {I : Type} [Fintype I]

/-- `μ` is the key of rank `h`, counted from 0. -/
def IsKeyOfRank (key : I → ℕ) (h μ : ℕ) : Prop := ∀ t, μ ≤ t ↔ h + 1 ≤ marks fun i => key i ≤ t

theorem exists_isKeyOfRank (key : I → ℕ) {h : ℕ} (lt : h < Fintype.card I) : ∃ μ, IsKeyOfRank key h μ := by
  have large : ∃ t, h + 1 ≤ marks fun i => key i ≤ t :=
    ⟨∑ i, key i, lt.trans_le <| card_le_card fun i hi => by simpa using single_le_sum (fun i _ => Nat.zero_le (key i)) hi⟩
  exact ⟨Nat.find large, fun t => ⟨fun le => (Nat.find_spec large).trans (marks_mono fun i h =>
    decide_eq_true ((of_decide_eq_true h).trans le)), Nat.find_min' large⟩⟩

theorem IsKeyOfRank.marks_lt {key : I → ℕ} {h μ : ℕ} (rank : IsKeyOfRank key h μ) (distinct : Function.Injective key) :
    (marks fun i => key i < μ) = h := by
  classical
  have upper : (marks fun i => key i < μ) ≤ h := by
    rcases μ with _ | μ
    · simp [marks]
    · simpa [Nat.lt_succ_iff] using (rank μ).not
  have atMostOne : #{i | key i = μ} ≤ 1 := card_le_one.2 fun i hi j hj => distinct (by simp_all)
  have lower : (marks fun i => key i ≤ μ) ≤ (marks fun i => key i < μ) + #{i | key i = μ} :=
    le_trans (card_le_card fun i => by simp; omega) (card_union_le _ _)
  have := (rank μ).1 le_rfl
  omega

/-- How each key compares with `μ` when the last `j` digits are ignored: whether it is less, and whether it is at most `μ`. -/
def comparisons (key : I → ℕ) (μ j : ℕ) (i : I) : Bool × Bool := (key i / 2 ^ j < μ / 2 ^ j, key i / 2 ^ j ≤ μ / 2 ^ j)

/-- Whether a key would be at most `μ` if the next digit of `μ` were 0. -/
def lowerHalf (x : F2 × Bool × Bool) : Bool := x.2.1 || x.2.2 && x.1.val = 0

/-- The comparison after one more digit, if the first argument says that this digit of `μ` is 0. -/
def nextComparison (x : Bool × F2 × Bool × Bool) : Bool × Bool :=
  if x.1 then (x.2.2.1, lowerHalf x.2) else (lowerHalf x.2, x.2.2.2)

/-- One step of the binary search: a count tells the next digit of `μ`. -/
def bisect (h : ℕ) (x : I → F2 × Bool × Bool) (i : I) : Bool × Bool :=
  nextComparison (decide (h + 1 ≤ marks fun i => lowerHalf (x i)), x i)

theorem IsKeyOfRank.comparisons_eq {k h μ : ℕ} {x : I → Fin k → F2} (rank : IsKeyOfRank (num ∘ x) h μ) (j : Fin k) :
    comparisons (num ∘ x) μ j = bisect h fun i => (x i j, comparisons (num ∘ x) μ (j + 1) i) := by
  have half (n : ℕ) : n / 2 ^ (j.val + 1) = n / 2 ^ j.val / 2 := (Nat.div_div_eq_div_mul ..).symm
  have lower (i : I) : lowerHalf (x i j, comparisons (num ∘ x) μ (j + 1) i) =
      decide (num (x i) / 2 ^ j.val ≤ 2 * (μ / 2 ^ j.val / 2)) := by
    rw [Bool.eq_iff_iff]
    simp only [lowerHalf, comparisons, half, ← num_div_two_pow_mod_two, Function.comp, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  have count (u : ℕ) : (h + 1 ≤ marks fun i => num (x i) / 2 ^ j.val ≤ u) ↔ μ / 2 ^ j.val ≤ u := by
    simp only [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos j)]
    exact (rank _).symm
  funext i
  simp only [bisect, nextComparison, lower, count, decide_eq_true_eq]
  split <;> simp only [comparisons, half, Function.comp, Prod.mk.injEq, decide_eq_decide] <;> omega

theorem hasCirc_bisect (r h : ℕ) : HasCirc (bisect (I := Fin (2 ^ r)) h) (224 * 2 ^ r) := by
  have halves : HasCirc (fun (x : Fin (2 ^ r) → F2 × Bool × Bool) i => lowerHalf (x i)) _ :=
    .pi_const fun i => (HasCirc.table lowerHalf).comp_proj (by fun_prop)
  have next : HasCirc (fun (z : (Fin (2 ^ r) → F2 × Bool × Bool) × Bool) i => nextComparison (z.2, z.1 i)) _ :=
    .pi_const fun i => (HasCirc.table nextComparison).comp_proj (by fun_prop)
  exact (((hasCirc_le_marks r (h + 1)).comp halves).share next).mono (by simp; omega)

/-- **Selection.** A circuit of linear size marks the `h` smallest of `2 ^ r` distinct keys. -/
theorem exists_hasCirc_smallest (k : ℕ) {r h : ℕ} (lt : h < 2 ^ r) :
    ∃ small : (Fin (2 ^ r) → Fin k → F2) → Fin (2 ^ r) → Bool, HasCirc small (k * (224 * 2 ^ r)) ∧
      ∀ x, Function.Injective x → marks (small x) = h ∧ ∀ i j, small x i → small x j = false → num (x i) < num (x j) := by
  choose μ rank using fun x : Fin (2 ^ r) → Fin k → F2 => exists_isKeyOfRank (num ∘ x) (h := h) (by simpa using lt)
  have μ_lt (x) : μ x < 2 ^ k := (Nat.le_sub_one_iff_lt (Nat.two_pow_pos k)).1 <| (rank x _).2 <| by
    simpa [marks, Nat.le_sub_one_of_lt (num_lt _)] using lt
  have search := HasCirc.iterate (st := fun t x => comparisons (num ∘ x) (μ x) (k - t)) (n := k) (t := 0)
    (step := fun t z => bisect h fun i => (if lt : t < k then z.1 i ⟨k - (t + 1), by omega⟩ else 0, z.2 i))
    ((IsProj.const fun _ => (false, true)).hasCirc.congr fun x => funext fun i => by
      simp [comparisons, Nat.div_eq_of_lt (μ_lt x), Nat.div_eq_of_lt (num_lt (x i))])
    (fun t lt => (hasCirc_bisect r h).comp_proj (by simp only [dite_eq_left lt]; fun_prop))
    fun t lt x => by
      simp only [dite_eq_left lt, show k - t = k - (t + 1) + 1 by omega]
      exact (rank x).comparisons_eq ⟨k - (t + 1), by omega⟩
  refine ⟨fun x i => num (x i) < μ x, ?_, fun x distinct => ⟨(rank x).marks_lt (num_injective.comp distinct), fun i j => ?_⟩⟩
  · exact ((IsProj.comp_circ (g := fun (y : Fin (2 ^ r) → Bool × Bool) i => (y i).1) (by fun_prop) search).congr
      fun x => by simp [comparisons]).mono (by omega)
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega

end Complexity
