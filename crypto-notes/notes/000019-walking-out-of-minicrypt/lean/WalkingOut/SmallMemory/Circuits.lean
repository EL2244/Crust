import WalkingOut.Codes.Circuits
import WalkingOut.Runs.Plans
import WalkingOut.SmallMemory.Names
import WalkingOut.SmallMemory.Turns

/-!
# The parties have few states and small circuits

Each party has at most `(q n λ)⁸` states. A turn consists of a few moves, masks and row reductions, so it takes
polynomial time.
-/

noncomputable section
namespace WalkingOut.InSequence
open Complexity Cryptography Filter
open Fintype (card)

/-! ## Counting states -/

/-- Bob's state is a bit, one of `4 (L + 1)` plans and one of `|U|` indices. -/
theorem card_bobMemory (F : Type) [Fintype F] (n k : ℕ) :
    Nat.card (BobMemory F n k) = 2 * (4 * (k + 1) * numMoves F n) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, card_moveIndex]
  simp [mul_add]

/-- Alice's is a bit and one of `N + 1` counts. -/
theorem card_aliceMemory (N : ℕ) : Nat.card (AliceMemory N) = 2 * (N + 1) := by simp

/-- **Both parties have polynomially many states.** We will take `x = q n λ`. -/
theorem few_states {F : Type} [Fintype F] {n k lam x : ℕ} (lt : k < n) (large : 4 ≤ x) (hq : card F ≤ x) (hn : n ≤ x)
    (hlam : lam ≤ x) : Nat.card (BobMemory F n k) ≤ x ^ 8 ∧ Nat.card (AliceMemory (numRuns k lam)) ≤ x ^ 8 := by
  have hk : k + 1 ≤ x := by omega
  have one : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [card_bobMemory, card_aliceMemory, numMoves, numRuns]
  constructor
  · calc 2 * (4 * (k + 1) * (card F * n ^ 2 + 1))
      _ ≤ 2 * (4 * x * (x * x ^ 2 + x ^ 3)) := by gcongr
      _ = 2 ^ 4 * x ^ 4 := by ring
      _ ≤ x ^ 4 * x ^ 4 := by gcongr; omega
      _ = x ^ 8 := by ring
  · calc 2 * (256 * lam * (k + 1) ^ 2 + 1)
      _ ≤ 2 * (256 * x * x ^ 2 + 256 * x ^ 3) := by gcongr; omega
      _ = 4 ^ 5 * x ^ 3 := by ring
      _ ≤ x ^ 5 * x ^ 3 := by gcongr
      _ = x ^ 8 := by ring

/-- So names of `16 ⌊log₂ x⌋` bits are enough, and there are still only polynomially many of them. -/
theorem number_of_names {x : ℕ} (two : 2 ≤ x) : x ^ 8 ≤ 2 ^ (16 * Nat.log 2 x) ∧ 2 ^ (16 * Nat.log 2 x) ≤ x ^ 16 := by
  have := Nat.log_pos one_lt_two two
  constructor
  · calc x ^ 8
      _ ≤ (2 ^ (Nat.log 2 x + 1)) ^ 8 := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two x).le 8
      _ ≤ 2 ^ (16 * Nat.log 2 x) := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
  · rw [pow_mul']
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 16

/-! ## Circuits -/

open Parameters (encoding)

theorem ptime_runs : PTime encoding fun p => numRuns p.k p.lam := by
  unfold numRuns
  ptime

/-- Bob's turn has one polynomial size in all rounds and over all fields. -/
theorem bobTurn_sized : ∀ᶠ c in atTop, ∀ (p : Parameters) (round : Bool × Fin (p.k + 2)),
    HasCirc (bobTurn (F := p.F) (n := p.n) (k := p.k) round.1 round.2) (p.size ^ c) :=
  Parameters.hasCirc _ (by dsimp only [bobTurn, bobAsks, Code.rightPart]; ptime)

/-- So has Alice's. -/
theorem aliceTurn_sized : ∀ᶠ c in atTop, ∀ (p : Parameters) (t : Fin (p.k + 2)),
    HasCirc (aliceTurn (F := p.F) (n := p.n) (k := p.k) (N := numRuns p.k p.lam) t) (p.size ^ c) :=
  have := ptime_runs
  Parameters.hasCirc _ (by dsimp only [aliceTurn, onCodes]; ptime)

/-- Messages and states have polynomial length. -/
theorem lengths_are_polynomial : ∀ᶠ c in atTop, ∀ p : Parameters,
    len (Message p.F p.n p.k) + len (BobMemory p.F p.n p.k) + len (AliceMemory (numRuns p.k p.lam)) ≤ p.size ^ c := by
  have message : PSpace encoding fun p => Message p.F p.n p.k := by ptime
  have bob : PSpace encoding fun p => BobMemory p.F p.n p.k := by ptime
  have alice : PSpace encoding fun p => AliceMemory (numRuns p.k p.lam) := .prod (.const _) (pspace_fin ptime_runs.succ)
  exact Parameters.le_pow _ (((PTime.len message.idx).addNat (.len bob.idx)).addNat (.len alice.idx)).pbound

/-- **The parties are efficient, and their states fit into `16 log₂ (q n λ)` bits.** -/
theorem parties_sized : ∀ᶠ c in atTop, ∀ p : Parameters, 1 ≤ p.k → 1 ≤ p.lam →
    (parties p.F p.n p.k (numRuns p.k p.lam)).Sized (16 * Nat.log 2 (card p.F * p.n * p.lam)) (p.size ^ c) := by
  filter_upwards [Parameters.le_pow fun p => (card p.F * p.n * p.lam) ^ 16, lengths_are_polynomial, bobTurn_sized,
    aliceTurn_sized] with c tables short bob alice p steps some_runs
  have lt := p.lt.out
  have field : 2 ≤ card p.F := Fintype.one_lt_card
  have large : 2 * 2 * 1 ≤ card p.F * p.n * p.lam := by gcongr; omega
  have divisor {d : ℕ} : d ∣ card p.F * p.n * p.lam → d ≤ card p.F * p.n * p.lam := Nat.le_of_dvd (by omega)
  obtain ⟨his, hers⟩ := few_states lt large (divisor ((dvd_mul_right ..).mul_right _))
    (divisor ((dvd_mul_left ..).mul_right _)) (divisor (dvd_mul_left ..))
  obtain ⟨enough, few⟩ := number_of_names (x := card p.F * p.n * p.lam) (by omega)
  exact {
    few := ⟨his.trans enough, hers.trans enough⟩
    tables := few.trans (tables p)
    short := short p
    bob := fun r => bob p (r = 0, .ofNat _ r)
    alice := fun r => alice p (.ofNat _ r) }

end WalkingOut.InSequence
