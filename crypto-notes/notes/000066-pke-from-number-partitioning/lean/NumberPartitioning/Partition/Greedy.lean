import NumberPartitioning.Background.Comparison
import NumberPartitioning.Background.Polynomial

/-!
# Putting each number on the lighter side

Giving `y` the sign opposite to the running total takes the absolute total `T` to at most `max(T - |y|, |y|)`. A circuit does
this for `n` numbers in one pass.
-/

noncomputable section
namespace NumberPartitioning.Greedy
open Complexity Cryptography Finset
variable {n : ℕ}

/-- The total after `y` has been given the sign opposite to `T`. -/
def step (T y : ℤ) : ℤ := if 0 ≤ T ↔ 0 ≤ y then T - y else T + y

/-- The total after the first `i` numbers. -/
def total (y : Fin n → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => if h : i < n then step (total y i) (y ⟨i, h⟩) else total y i

/-- Whether the number `i` is subtracted. -/
def subtracts (y : Fin n → ℤ) (i : Fin n) : Bool := 0 ≤ total y i ↔ 0 ≤ y i

theorem total_succ (y : Fin n → ℤ) (i : Fin n) : total y (i + 1) = step (total y i) (y i) := dite_eq_left i.2

theorem sum_eq_total (y : Fin n → ℤ) : ∑ i, (if subtracts y i then -y i else y i) = total y n := by
  have telescope := sum_range_sub (total y) n
  rw [← Fin.sum_univ_eq_sum_range (fun i => total y (i + 1) - total y i)] at telescope
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (telescope.trans (sub_zero _))
  simp only [total_succ, step, subtracts, decide_eq_true_eq]
  split_ifs <;> omega

/-- The total stays within the given bounds, if each number fits within the next bound and covers the drop to it. -/
theorem natAbs_total_le (y : Fin n → ℤ) (bound : ℕ → ℕ)
    (fits : ∀ i, (y i).natAbs ≤ bound (i + 1) ∧ bound i ≤ bound (i + 1) + (y i).natAbs) :
    ∀ i ≤ n, (total y i).natAbs ≤ bound i
  | 0, _ => Nat.zero_le _
  | i + 1, lt => by
    have before := natAbs_total_le y bound fits i (Nat.le_of_lt lt)
    have fit := fits ⟨i, lt⟩
    rw [total_succ y ⟨i, lt⟩, step]
    dsimp only at fit ⊢
    split_ifs <;> omega

/-- One pass over `n` numbers of `m` bits takes `n poly(m)` gates. -/
theorem hasCirc_subtracts : ∃ c : ℕ, ∀ {X : Type} [Bits X] {m q n s b : ℕ} [NeZero q] {y : X → Fin n → ℤ},
    2 ≤ m → q ≤ 2 ^ m → 2 * b < q → (∀ x i, (y x i).natAbs ≤ b) → HasCirc (fun x i => (y x i : ZMod q)) s →
      HasCirc (fun x => subtracts (y x)) (2 * n * m ^ c + s) := by
  obtain ⟨c, one_step⟩ : ∃ c : ℕ, ∀ (m q : ℕ) [NeZero q], 2 ≤ m → q ≤ 2 ^ m → ∃ next : ZMod q × ZMod q → ZMod q × Bool,
      HasCirc next (m ^ c) ∧ ∀ T y : ℤ, 2 * T.natAbs < q → 2 * y.natAbs < q →
      next (T, y) = ((step T y : ZMod q), decide (0 ≤ T ↔ 0 ≤ y)) := by
    apply Exists.intro
    intro m q _ hm hq
    classical
    refine ⟨fun v => if 0 ≤ v.1.valMinAbs ↔ 0 ≤ v.2.valMinAbs then (v.1 - v.2, true) else (v.1 + v.2, false), ?_,
      fun T y hT hy => ?_⟩
    · apply HasCirc.mono
      · circuit [hasTest_le_valMinAbs]
      · polynomial [len_zmod_le hq]
    · by_cases h : 0 ≤ T ↔ 0 ≤ y <;> simp [valMinAbs_intCast hT, valMinAbs_intCast hy, step, h]
  refine ⟨c, fun {X} _ {m q n s b} _ {y} hm hq room small numbers => ?_⟩
  obtain ⟨next, size, correct⟩ := one_step m q hm hq
  -- The circuit works on the residues of the numbers, and needs to be right only if the numbers are small.
  let Small : Type := {y : Fin n → ℤ // ∀ i, (y i).natAbs ≤ b}
  let _ : Bits Small := .comap fun y i => (y.1 i : ZMod q)
  have read (i : Fin n) : IsProj fun y : Small => (y.1 i : ZMod q) := fun j => Or.inl ⟨(⟨i, j⟩ : Σ _, _), rfl⟩
  have at_step (y : Small) (i : Fin n) : next (total y.1 i, y.1 i) = ((total y.1 (i + 1) : ZMod q), subtracts y.1 i) := by
    have := natAbs_total_le y.1 (fun _ => b) (fun i => ⟨y.2 i, Nat.le_add_right _ _⟩) i i.2.le
    rw [correct _ _ (by omega) (by have := y.2 i; omega), total_succ, subtracts]
  have use (i : Fin n) : HasCirc (fun v : Small × (Fin n → ZMod q) => next (v.2 i, v.1.1 i)) (m ^ c) :=
    size.comp_proj (((IsProj.apply i).comp IsProj.id.snd).prodMk ((read i).comp IsProj.id.fst))
  have totals : HasCirc (fun (y : Small) (i : Fin n) => (total y.1 i : ZMod q)) (Fintype.card (Fin n) * m ^ c) := by
    refine .rank Fin.val (step := fun i v => match i with
      | ⟨0, _⟩ => 0
      | ⟨i + 1, h⟩ => (next (v.2 ⟨i, by omega⟩, v.1.1 ⟨i, by omega⟩)).1) ?_ ?_ ?_
    · rintro ⟨_ | i, h⟩
      exacts [(IsProj.const 0).hasCirc, IsProj.id.fst.comp_circ (use ⟨i, by omega⟩)]
    · rintro ⟨_ | i, h⟩ y w w' same
      exacts [rfl, congrArg (fun T => (next (T, _)).1) (same ⟨i, by omega⟩ i.lt_succ_self)]
    · rintro y ⟨_ | i, h⟩
      exacts [Int.cast_zero, (congrArg Prod.fst (at_step y ⟨i, by omega⟩)).symm]
  have signs := totals.share (HasCirc.pi_const (f := fun (v : Small × (Fin n → ZMod q)) i => (next (v.2 i, v.1.1 i)).2)
    fun i => IsProj.id.snd.comp_circ (use i))
  refine ((signs.comp (f := fun x => (⟨y x, small x⟩ : Small)) numbers).mono
    (le_of_eq (by rw [Fintype.card_fin]; ring))).congr
    fun x => funext fun i => (congrArg Prod.snd (at_step ⟨y x, small x⟩ i)).symm

end NumberPartitioning.Greedy
