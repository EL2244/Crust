import CoinFlipping.Background.Countable
import CoinFlipping.Fibers

/-!
# The value of a coalition

A coalition that attacks a protocol plays a game against chance. We compute the value of this game by backward
induction, and show that it is the supremum of what strategies achieve. The later arguments speak only of values.
-/

noncomputable section

namespace CoinFlipping

open scoped ENNReal

variable {n n' : ℕ} {Msg Msg' : Type}

theorem length_of_mem_support_run {Q : Finset (Fin n)} {honest : Transcript n Msg → Fin n → PMF Msg}
    {σ : Strategy Q Msg} {r : ℕ} {t : Transcript n Msg} (h : t ∈ (run honest σ r).support) : t.length = r := by
  induction r generalizing t with
  | zero => rw [(PMF.mem_support_pure_iff ..).1 h]; rfl
  | succ r ih =>
    obtain ⟨s, hs, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    simp [ih hs]

/-- A coalition, what it is up against, and what it wants. -/
structure Game (n : ℕ) (Msg : Type) where
  /-- How the honest players choose their messages. -/
  honest : Transcript n Msg → Fin n → PMF Msg
  coalition : Finset (Fin n)
  /-- The messages that a corrupted player may send. -/
  allowed : Transcript n Msg → Fin n → Set Msg
  /-- The coalition's gain at the end. -/
  payoff : Transcript n Msg → ℝ≥0∞

namespace Game

variable (G : Game n Msg)

/-- The rounds that the coalition can bring about after `t`, if the honest messages are those in `x`. -/
def replies (t : Transcript n Msg) (x : Fin n → Msg) : Set (Fin n → Msg) :=
  {y | y ∈ fiber G.coalition x ∧ ∀ i ∈ G.coalition, y i ∈ G.allowed t i}

/-- The best expected payoff with `k` rounds to go after the transcript `t`. -/
def value : ℕ → Transcript n Msg → ℝ≥0∞
  | 0, t => G.payoff t
  | k + 1, t => expect (independent (G.honest t)) fun x => ⨆ y ∈ G.replies t x, value k (t ++ [y])

/-- The strategy sends only messages that are allowed. -/
def Allows (σ : Strategy G.coalition Msg) : Prop := ∀ t x i, σ t x i ∈ G.allowed t i.1

/-- What is left of the game after a first round `y`. -/
def after (y : Fin n → Msg) : Game n Msg :=
  ⟨fun t => G.honest (y :: t), G.coalition, fun t => G.allowed (y :: t), fun t => G.payoff (y :: t)⟩

theorem value_cons (y : Fin n → Msg) (k : ℕ) (t : Transcript n Msg) : G.value k (y :: t) = (G.after y).value k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp only [value, List.cons_append, ih]; rfl

variable {G}

theorem value_le_one (h : ∀ t, G.payoff t ≤ 1) (k : ℕ) (t : Transcript n Msg) : G.value k t ≤ 1 := by
  induction k generalizing t with
  | zero => exact h t
  | succ k ih => exact expect_le fun x _ => iSup₂_le fun y _ => ih _

/-! ## Values and strategies -/

/-- No strategy does better than the value. -/
theorem expect_run_le_value {σ : Strategy G.coalition Msg} (hσ : G.Allows σ) (r : ℕ) :
    expect (run G.honest σ r) G.payoff ≤ G.value r [] := by
  suffices ∀ k, expect (run G.honest σ r) (G.value k) ≤ G.value (r + k) [] from this 0
  induction r with
  | zero => simp [run]
  | succ r ih =>
    intro k
    rw [Nat.add_right_comm, run, expect_bind]
    refine (expect_mono fun t _ => ?_).trans (ih (k + 1))
    rw [expect_map]
    refine expect_mono fun x _ => le_iSup₂_of_le (σ.round t x) ⟨fun i hi => dite_eq_right hi, fun i hi => ?_⟩ le_rfl
    simpa only [Strategy.round, dite_eq_left hi] using hσ t _ ⟨i, hi⟩

/-- There is a reply within `ε` of the best, and it can be chosen from the honest messages alone. -/
private theorem exists_good_reply {t : Transcript n Msg} (nonempty : ∀ i, (G.allowed t i).Nonempty)
    {φ : (Fin n → Msg) → ℝ≥0∞} (bounded : ∀ y, φ y ≤ 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) (z : {i // i ∉ G.coalition} → Msg) :
    ∃ y : Fin n → Msg, (∀ i ∈ G.coalition, y i ∈ G.allowed t i) ∧ (∀ i, y i.1 = z i) ∧
      ∀ x, (∀ i, x i.1 = z i) → ⨆ y' ∈ G.replies t x, φ y' ≤ φ y + ε := by
  let Y := {y : Fin n → Msg // (∀ i ∈ G.coalition, y i ∈ G.allowed t i) ∧ ∀ i, y i.1 = z i}
  have : Nonempty Y := ⟨fun i => if h : i ∈ G.coalition then (nonempty i).choose else z ⟨i, h⟩,
    fun i hi => by simpa only [dite_eq_left hi] using (nonempty i).choose_spec, fun i => dite_eq_right i.2⟩
  have lt : ⨆ y : Y, φ y < (⨆ y : Y, φ y) + ε :=
    ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun y => bounded y)) hε
  rw [ENNReal.iSup_add] at lt
  obtain ⟨y, hy⟩ := lt_iSup_iff.1 lt
  refine ⟨y, y.2.1, y.2.2, fun x hx => iSup₂_le fun y' hy' => le_trans ?_ hy.le⟩
  exact le_iSup (fun y : Y => φ y) ⟨y', hy'.2, fun i => (hy'.1 i i.2).trans (hx i)⟩

/-- Every payoff below the value is achieved by some strategy. -/
theorem exists_strategy (nonempty : ∀ t i, (G.allowed t i).Nonempty) (bounded : ∀ t, G.payoff t ≤ 1) {r : ℕ}
    {v : ℝ≥0∞} (hv : v < G.value r []) : ∃ σ, G.Allows σ ∧ v ≤ expect (run G.honest σ r) G.payoff := by
  obtain ⟨δ, δ0, hδ⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hv
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ≥0∞, ε ≠ 0 ∧ r * ε ≤ δ :=
    ⟨δ / r, (ENNReal.div_pos (by exact_mod_cast δ0.ne') (ENNReal.natCast_ne_top r)).ne', ENNReal.mul_div_le⟩
  -- The strategy gives up at most `ε` in each round.
  choose y allowed agrees good using fun t => exists_good_reply (nonempty t)
    (fun y => value_le_one bounded (r - t.length - 1) (t ++ [y])) ε0
  let σ : Strategy G.coalition Msg := fun t z i => y t z i
  have round (t x) : σ.round t x = y t fun j => x j := funext fun i => by
    by_cases hi : i ∈ G.coalition
    · exact dite_eq_left hi
    · exact (dite_eq_right hi).trans (agrees t (fun j => x j) ⟨i, hi⟩).symm
  have main (j k : ℕ) (h : j + k = r) : G.value r [] ≤ expect (run G.honest σ j) (G.value k) + j * ε := by
    induction j generalizing k with
    | zero => simp [run, ← h]
    | succ j ih =>
      refine (ih (k + 1) (by omega)).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul, add_comm _ ε, ← add_assoc, run, expect_bind]
      refine add_le_add ?_ le_rfl
      rw [← expect_const (run G.honest σ j) ε, ← expect_add]
      refine expect_mono fun t ht => ?_
      obtain rfl : r - t.length - 1 = k := by rw [length_of_mem_support_run ht]; omega
      rw [expect_map, ← expect_const (independent (G.honest t)) ε, ← expect_add]
      exact expect_mono fun x _ => by rw [round]; exact good t _ x fun _ => rfl
  refine ⟨σ, fun t z i => allowed t z i i.2, ENNReal.le_of_add_le_add_right (a := δ) ENNReal.coe_ne_top ?_⟩
  exact hδ.le.trans ((main r 0 rfl).trans (add_le_add le_rfl hε))

/-! ## Comparing two games -/

/-- One round of a simulation. If the honest messages of two games can be coupled so that every reply in the first is
matched by a reply in the second, then the second game is at least as good for the coalition. -/
theorem value_succ_le {G' : Game n' Msg'} {k k' : ℕ} {t : Transcript n Msg} {t' : Transcript n' Msg'} {Ω : Type}
    (π : PMF Ω) {x : Ω → Fin n → Msg} {x' : Ω → Fin n' → Msg'} (hx : π.map x = independent (G.honest t))
    (hx' : π.map x' = independent (G'.honest t'))
    (matched : ∀ ω ∈ π.support, ∀ y ∈ G.replies t (x ω), ∃ y' ∈ G'.replies t' (x' ω),
      G.value k (t ++ [y]) ≤ G'.value k' (t' ++ [y'])) : G.value (k + 1) t ≤ G'.value (k' + 1) t' := by
  rw [value, value, ← hx, ← hx', expect_map, expect_map]
  refine expect_mono fun ω hω => iSup₂_le fun y hy => ?_
  obtain ⟨y', hy', le⟩ := matched ω hω y hy
  exact le_iSup₂_of_le y' hy' le

end Game

end CoinFlipping
