import ArbitraryGates.Level.Masks
import ArbitraryGates.Level.ThreeMoves
import ArbitraryGates.Moves.Butterfly
import ArbitraryGates.Moves.RadixSort
import ArbitraryGates.Moves.Ranks
import ArbitraryGates.Moves.SevenHops
import ArbitraryGates.Moves.Sparse
import Shared.Probability.Concentration.CountingEvents

/-! # What the previous level can move (Section 10)

This file fixes the parameters and collects the tools of `Moves/`. Each tool costs as much as O(L) passes over the
groups. The words of the new level are `L` times as long as those of a pass, so this is a constant number of passes for
each bit. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {G L arrays b d h p u w x : ℕ} {T : Type} [Fintype T]

/-- The parameters of a level. The previous level has addresses of `b` bits, and one call to it handles `G` groups.
These hold an L⁻⁶ fraction of the positions (L⁻¹³ in the paper), so a level makes O(L⁷) calls where the paper makes
O(L¹⁴). Each position will add `x` to the accuracy. -/
structure Sizes (L b x G arrays : ℕ) : Prop where
  power : ∃ l ≥ 128, L = 2 ^ l
  length : b = L ^ 13 * x
  long : L ≤ x
  calls : ∃ n ≥ 4, arrays = L ^ 6 * n ∧ G = n * 2 ^ (L * b - b)

namespace Sizes

theorem large (sizes : Sizes L b x G arrays) : 2 ^ 128 ≤ L :=
  sizes.power.elim fun _ h => h.2 ▸ Nat.pow_le_pow_right two_pos h.1

theorem pos (sizes : Sizes L b x G arrays) : 0 < L := (Nat.two_pow_pos _).trans_le sizes.large

theorem le_length (sizes : Sizes L b x G arrays) {k : ℕ} (le : k ≤ 13) : 2 ^ 128 * L ^ k ≤ b := by
  have := sizes.large
  rw [sizes.length, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) le) (this.trans sizes.long)

theorem batch (sizes : Sizes L b x G arrays) : G ∣ arrays * 2 ^ (L * b - b) := by
  obtain ⟨n, -, rfl, rfl⟩ := sizes.calls
  exact ⟨L ^ 6, by ring⟩

/-- The number `h` of exceptions, of the order of an L⁻¹³ fraction of the positions (L⁻¹² in the paper). At `b / 32`
bits each they give the accuracy that we need, and they are few enough for a sparse send-receive. -/
theorem exists_exceptions (sizes : Sizes L b x G arrays) : ∃ y h, b = 32 * y ∧
    3125 * (arrays * 2 ^ (L * b) * x) = y * h ∧ 2 * (sparsity * L ^ 6) ^ 2 * (2 * h) ≤ arrays * 2 ^ (L * b + 5) := by
  obtain ⟨l, _, power⟩ := sizes.power
  obtain ⟨y, digits⟩ : 2 ^ 5 ∣ b := by
    rw [sizes.length, power, ← pow_mul]
    exact (pow_dvd_pow 2 (by omega)).mul_right x
  obtain ⟨m, positions⟩ : L ^ 13 ∣ arrays * 2 ^ (L * b) := by
    have : l * 13 ≤ L * b :=
      Nat.mul_le_mul (power ▸ l.lt_two_pow_self.le) (by linarith [sizes.le_length (Nat.zero_le _)])
    exact (show L ^ 13 = 2 ^ (l * 13) by rw [power, pow_mul]) ▸ (pow_dvd_pow 2 this).mul_left _
  refine ⟨y, 10 ^ 5 * m, digits, ?_, ?_⟩
  · rw [positions]
    linarith [congrArg (· * m) (digits.symm.trans sizes.length)]
  · rw [pow_add, ← mul_assoc arrays, positions, sparsity]
    linarith [Nat.mul_le_mul_left (L ^ 12 * m) sizes.large, Nat.zero_le (L ^ 12 * m)]

/-- Lemma 10.5 applies, for 32 places at each position. -/
theorem sendsFew (sizes : Sizes L b x G (Fintype.card T)) (S : Sorter O G b w u) (short : L * b + 5 < w)
    (few : 2 * (sparsity * L ^ 6) ^ 2 * h ≤ Fintype.card T * 2 ^ (L * b + 5)) :
    SendsFew O T (L * b + 5) w h (Fintype.card T * 2 ^ (L * b) * (10 ^ 16 * u)) := by
  obtain ⟨l, _, power⟩ := sizes.power
  obtain ⟨n, many, arrays, rfl⟩ := sizes.calls
  have : l < L := power ▸ l.lt_two_pow_self
  have : 2 ^ 128 * L ≤ b := by simpa only [pow_one] using sizes.le_length (k := 1) (by omega)
  have := Nat.mul_le_mul_right b sizes.large
  exact (S.sendsFew T power (by omega) (by omega) (by omega) short arrays many
    (Nat.mul_dvd_mul_left n (pow_dvd_pow 2 (by omega))) few).mono
    (by rw [pow_add]; linarith [Nat.zero_le (Fintype.card T * 2 ^ (L * b) * u)])

end Sizes

variable [DecidableEq T] [Nonempty T]

/-- The butterfly network, in all arrays at once. -/
theorem Router.readsAtGoal (R : Router O G L b d p) (batch : G ∣ Fintype.card T * 2 ^ (L * b - b)) :
    ∃ Routable : Labels T (Word (L * b)) → Prop, (∀ a, Routable a → Bijective (goal a)) ∧
      1 / 2 ^ (2 * (Fintype.card T * 2 ^ (L * b) * L)) ≤ (unif _).pr Routable ∧
      ∀ (ω : Type) [Strings ω], len ω ≤ 4 * (L * b) →
        ReadsAtGoal O Routable ω (10 ^ 4 * (Fintype.card T * 2 ^ (L * b) * (L * p))) := by
  obtain ⟨Routable, permutes, frequent, reads⟩ := R.butterfly batch
  refine ⟨fun a => ∀ t, Routable fun i => a (t, i), fun a routable => bijective_goal.2 fun t => permutes _ (routable t),
    ?_, fun ω _ short => ?_⟩
  · calc _ = ∏ _t : T, (1 : ℝ) / 2 ^ (2 * L * 2 ^ (L * b)) := by
          rw [prod_const, card_univ, one_div_pow, ← pow_mul]
          exact congrArg (fun k => (1 : ℝ) / 2 ^ k) (by ring)
      _ ≤ ∏ _t : T, (unif _).pr Routable := prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => frequent
      _ = _ := by
          rw [← pr_unif_forall_mem, ← pr_unif_equiv (Equiv.curry T _ _)]
          simp only [mem_univ, forall_const]
          rfl
  · have base := R.base_pos
    have : len ω < p := by have := Nat.mul_pos base R.pos; have := R.words; omega
    refine (((reads ω short).each (N' := 1) T (by simp)).start (s := 0) fun x t =>
      (fun i => x.1 (t, i), fun i => x.2 (t, i))).output (s := 0) (fun z i => z.2 i.1 i.2) ?_ fun _ h => h
    exact fun x z read => ⟨fun t => (read t).1, funext fun i => congrFun (read i.1).2 i.2⟩

/-- What a level with the arrays `T` and addresses of `B` bits gets from the level below, each item at the cost `c`. -/
structure Equipment (O : Oracle) (T : Type) [Fintype T] [DecidableEq T] (L B d E c : ℕ) where
  /-- The labels that get through the butterfly network without a collision. -/
  Routable : Labels T (Word B) → Prop
  permutes : ∀ a, Routable a → Bijective (goal a)
  frequent : 1 / 2 ^ (2 * (Fintype.card T * 2 ^ B * L)) ≤ (unif _).pr Routable
  /-- A position can read the key of its destination. -/
  keys : ReadsAtGoal O Routable (Word (3 * B)) c
  /-- It can learn a long, nearly uniform mask that its destination has drawn. -/
  masks : DeliversMasks O E Routable (Word (128 * L * B)) c
  /-- A long word and its label can take a nearly uniform step. -/
  steps : TakesSteps O E T (Word B) (Word B × Word (64 * (L * B))) c
  /-- The arrays can be ranked by keys of `d` bits. -/
  ranking : Runs O 1 (tensor T fun (key : Word B → Word d) r => 𝟙[r = ranks key]) c

/-- **The level below provides all this,** with the accuracy Ω(x) and the cost of O(L) passes for each position. -/
theorem Router.equipment (R : Router O G L b d p) (sizes : Sizes L b x G (Fintype.card T)) :
    Nonempty (Equipment O T L (L * b) (L * d) (2000 * (Fintype.card T * 2 ^ (L * b) * x))
      (10 ^ 30 * (Fintype.card T * 2 ^ (L * b) * (L * p)))) := by
  obtain ⟨y, h, digits, gain, sparse⟩ := sizes.exists_exceptions
  have base := sizes.pos
  have long : 2048 * (L * L) ≤ y := by linarith [sizes.le_length (k := 2) (by omega), Nat.zero_le (L * L)]
  have square := Nat.le_mul_self L
  have longer : b ≤ L * b := Nat.le_mul_of_pos_left b base
  have short : 128 * (L * b) ≤ 128 * L * (L * b) := Nat.mul_le_mul_right _ (by omega)
  have price : L * b ≤ p := by have := R.words; omega
  have guesses := R.guesses
  have positions := Nat.le_mul_of_pos_right (Fintype.card T * 2 ^ (L * b)) (base.trans_le sizes.long)
  have enough : 2000 * (Fintype.card T * 2 ^ (L * b) * x) + Fintype.card (T × Word (L * b)) ≤ y * h := by lengths; omega
  -- Passes give the butterfly network, and sorting within groups.
  obtain ⟨Routable, permutes, frequent, reads⟩ := R.readsAtGoal (T := T) sizes.batch
  have S := R.sorter
  -- Sorting gives the ranks, look-ups in the table of a generator, and the sparse send-receive.
  have ranking := S.array_ranks (d := L * d) longer (by omega) (by linarith [R.digits]) sizes.batch
  obtain ⟨generator, bias⟩ := exists_smallBias (w := 128 * L * (L * b)) (y := y)
    (by rw [digits]; linarith [Nat.mul_le_mul_left y long])
  have table := S.table (N := 1) (n := Fintype.card T * 2 ^ (L * b - b)) (T × Word (L * b)) generator
    (by lengths; rw [mul_assoc, Nat.pow_sub_mul_pow 2 longer]) (by simpa using sizes.batch)
    (by lengths; omega) (by simp)
  have few := sizes.sendsFew S (by omega) sparse
  -- These deliver the masks, and the seven hops take the steps.
  have tools : MaskTools O Routable generator _ _ _ (10 ^ 20 * (L * p)) :=
    { butterfly := Solves.le (reads _ (by lengths; omega))
      table := table.le
      few := few.mono (by cost)
      addresses := by simp
      words := by simp
      seeds := by lengths; omega
      price := Nat.add_one_le_iff.1 (by cost) }
  obtain ⟨k, seeds, step, expands, hops⟩ := seven_hops (S.mono (by omega)) few sizes.batch digits base (by omega)
    (by omega) ((Nat.mul_le_mul_right h y.lt_two_pow_self.le).trans' (by omega))
    (Word (L * b) × Word (64 * (L * (L * b)))) (by lengths; linarith)
  exact ⟨{
    Routable, permutes, frequent
    keys := Solves.le (reads _ (by lengths; omega))
    masks := (tools.delivers permutes bias (enough.trans (by gcongr; omega)) (by cost)).le
    steps := (hops.takesSteps expands enough).le
    ranking := (((ranking.runs ranks fun _ _ h => ⟨trivial, h⟩).finish (by simp) le_rfl).each T (by simp)).le }⟩

end ArbitraryGates
