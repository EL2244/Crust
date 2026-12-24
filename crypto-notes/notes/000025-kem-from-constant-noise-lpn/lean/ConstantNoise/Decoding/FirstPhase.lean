import ConstantNoise.Coins.Reading
import ConstantNoise.Coins.Reuse
import ConstantNoise.Decoding.Partitions
import ConstantNoise.Decoding.Patterns
import ConstantNoise.Decoding.Step

/-!
# The first phase

The solver searches for a good partition, with the trivial equation. It then shuffles the inner rows into 332 cells
and reads the pattern, with equations that are unions of cells. Here its coins are taken as ideal.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Finset Equiv
variable {g J m N d w : ℕ} {τ : Type}

/-- The partition `ρ` with other inner rows. -/
def withInner (ρ : Role g J m → Fin N) (rows : Fin m → Fin N) : Role g J m → Fin N :=
  Sum.elim (fun i => ρ (.inl i)) (Sum.elim (fun _ => ρ (.inr first)) (Sum.elim (fun j => ρ (.inr (guess j))) rows))

/-- The partition `ρ` with its inner rows in a random order. This divides them into random cells. -/
def shuffleInner (ρ : Role g J m → Fin N) : Law (Role g J m → Fin N) :=
  (shuffle fun i => ρ (.inr (inner i))).map (withInner ρ)

theorem bijective_withInner {ρ : Role g J m → Fin N} (h : ρ.Bijective) (π : Perm (Fin m)) :
    (withInner ρ fun i => ρ (.inr (inner (π i)))).Bijective := by
  have : (withInner ρ fun i => ρ (.inr (inner (π i)))) = ρ ∘ sumCongr (.refl _) (sumCongr (.refl _) (sumCongr (.refl _) π)) := by
    funext s
    rcases s with _ | _ | _ | _ <;> rfl
  exact this ▸ h.comp (Equiv.bijective _)

/-- A coin is a partition together with an equation on its inner rows. -/
abbrev Coin (g J m N : ℕ) : Type := (Role g J m → Fin N) × (Fin m → F2) × F2

/-- An attempt shuffles the inner rows of a partition, and tosses the coins of random equations on the cells. Its result
is the new partition, and the equations for which heads were seen. -/
def attempt (cell : Fin m → Fin d) (reads cap : ℕ) (coin : Coin g J m N → Law Bool) (ρ : Role g J m → Fin N) :
    Law ((Role g J m → Fin N) × (Fin cap → Equation d)) :=
  (shuffleInner ρ).bind fun ρ =>
    (collect (headsOnly fun q => coin (ρ, fun i => q.1 (cell i), q.2)) reads cap).map fun heads => (ρ, heads)

/-- The search, and then one attempt with the partition that it has found. -/
def firstPhase (e : Role g J m ≃ Fin N) (cell : Fin m → Fin d) (rule : SearchRule) (blocks reads cap : ℕ)
    (coin : Coin g J m N → Law Bool) : Law ((Role g J m → Fin N) × (Fin cap → Equation d)) :=
  (search rule (randomPartition e) (fun ρ => coin (ρ, 0, 0)) 128 blocks).bind (attempt cell reads cap coin)

/-! ## The number of tosses -/

/-- The search makes `B` tosses in each block, of coins that it has drawn. -/
theorem tosses_searchFrom {C D α : Type} {allowed : D → Prop} (rule : SearchRule) {draw : Law C} (name : C → D) (B : ℕ)
    (drawn : ∀ c ∈ draw.support, allowed (name c)) {R : ℕ} {next : C → (D → Law Bool) → Law α}
    (after : ∀ c, allowed (name c) → Tosses allowed R (next c)) (blocks : ℕ) {c : C} (ok : allowed (name c)) (credit : ℤ) :
    Tosses allowed (R + blocks * B) fun coin =>
      (searchFrom rule draw (fun c => coin (name c)) B blocks c credit).bind fun c => next c coin := by
  have block {c} (ok : allowed (name c)) (B credit) :
      Tosses allowed B fun coin => creditAfter rule (coin (name c)) B credit := by
    induction B generalizing credit with
    | zero => exact .pure _
    | succ B ih => exact .toss ok fun _ => ih _
  induction blocks generalizing c credit with
  | zero => exact (after c ok).mono (by omega)
  | succ blocks ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    simp only [searchFrom, Law.bind_bind]
    refine (block ok B credit).bind fun credit _ => ?_
    by_cases alive : 0 ≤ credit
    · simpa only [ite_eq_left alive] using ih ok credit
    · simp only [ite_eq_right alive, Law.bind_bind]
      exact .draw draw fun c hc => ih (drawn c hc) _

/-- The first phase sees the instance only through this many tosses. -/
theorem tosses_firstPhase (e : Role g J m ≃ Fin N) (cell : Fin m → Fin d) (rule : SearchRule) (blocks reads cap : ℕ) :
    Tosses (fun c : Coin g J m N => c.1.Bijective) (reads + blocks * 128) (firstPhase e cell rule blocks reads cap) := by
  have reading (ρ : Role g J m → Fin N) (hρ : ρ.Bijective) : Tosses (fun c : Coin g J m N => c.1.Bijective) reads fun coin =>
      (collect (headsOnly fun q => coin (ρ, fun i => q.1 (cell i), q.2)) reads cap).map fun heads => (ρ, heads) :=
    (((Tosses.draw _ fun (q : Equation d) _ =>
      (Tosses.once (c := (ρ, fun i => q.1 (cell i), q.2)) hρ).map _).iid reads).map _).map _
  refine .draw _ fun ρ hρ => tosses_searchFrom rule (fun ρ => ((ρ, 0, 0) : Coin g J m N)) 128
    (fun _ => bijective_of_mem) (fun ρ hρ => .draw _ fun ρ' mem => reading ρ' ?_) blocks (bijective_of_mem hρ) _
  rw [shuffleInner, shuffle, law_map] at mem
  obtain ⟨π, rfl⟩ := mem_support_law.1 mem
  exact bijective_withInner hρ π

/-! ## The probability of success -/

/-- The first phase has succeeded: the partition has one hidden guess, at most three pairs of its 27 hidden inner rows
cancel, and their pattern agrees with more heads than any other. -/
def Located {cap : ℕ} (cell : Fin m → Fin d) (x : Str N) (ρ : Role g J m → Fin N) (heads : Fin cap → Equation d) : Prop :=
  ρ.Bijective ∧ (∃ j, (fun j => x (ρ (.inr (guess j)))) = Pi.single j 1) ∧
    ∃ hidden : Fin 27 → Fin m, (fun i => x (ρ (.inr (inner i)))) = marks hidden ∧
      let pattern := marks fun i => cell (hidden i)
      27 < hammingNorm pattern + 2 * 4 ∧ ∀ z ∈ patterns d 27, z ≠ pattern → agreement heads z < agreement heads pattern

theorem few_patterns : #(patterns 332 27) ≤ 3 * 2 ^ 130 := by
  simp only [card_patterns, Code.ballVolume_two, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- **An attempt with a good partition** succeeds unless four pairs cancel or the reading goes wrong. -/
theorem attempt_succeeds [Fintype τ] (place : Fin m ↪ Fin d × τ) (hd : d = 332) (size : Fintype.card τ = 4128)
    (many : 1346943 ≤ m) {x : Str N} {ρ : Role g J m → Fin N} (hρ : ρ.Bijective) (good : Good 27 (mergedSet fun s => x (ρ s)))
    {coin : Coin g J m N → Law Bool} {p p' : ℝ} {reads cap : ℕ} (lt : p < p') (enough : 272 ≤ reads * info p p')
    (room : 1.01 * (reads * p') + 2 ^ 20 ≤ cap)
    (coins : ∀ ρ r b, Good 27 (mergedSet fun s => x (ρ s)) →
      (coin (ρ, r, b)).pr (· = true) = if (fun i => x (ρ (.inr (inner i)))) ⬝ᵥ r = b then p' else p) :
    0.979 * 0.987 ≤ (attempt (fun i => (place i).1) reads cap coin ρ).pr
      fun result => Located (fun i => (place i).1) x result.1 result.2 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨one, guessed, hidden, inj, inside⟩ := good
  simp only [mergedSet_inr] at guessed inside
  have fewPairs : 0.979 ≤ (unif (Perm (Fin m))).pr fun π =>
      ¬hammingNorm (marks fun i => (place (π (hidden i))).1) + 2 * 4 ≤ 27 := by
    have many : (1346943 : ℝ) ≤ m := mod_cast many
    have bound := pr_shuffled_pairs_le place inj 4
    rw [size, show matchings 27 4 = 233107875 by decide +kernel, show Nat.choose 27 2 = 351 by decide +kernel] at bound
    replace bound := bound.trans (show _ ≤ (233107875 * (4128 / 1346943) ^ 4 + 351 / 1346943 : ℝ) by push_cast; gcongr)
    rw [Law.pr_not]
    linarith [bound.trans (show _ ≤ (0.021 : ℝ) by norm_num)]
  rw [attempt, shuffleInner, shuffle, ← law_comp law_inv, law_map, law_bind]
  refine mul_le_pr_bind fewPairs (by norm_num) fun π few => ?_
  -- After the shuffle, the hidden inner rows are at the images of their places.
  have moved : (fun i => x (ρ (.inr (inner (π⁻¹ i))))) = marks fun i => π (hidden i) := funext fun i => by
    rw [congrFun inside (π⁻¹ i), marks_apply, marks_apply]
    simp only [Perm.eq_inv_iff_eq]
  have stillGood : Good 27 (mergedSet fun s => x (withInner ρ (fun i => ρ (.inr (inner (π⁻¹ i)))) s)) := by
    refine ⟨(mergedSet_first _).trans ((mergedSet_first _).symm.trans one), ?_, _, π.injective.comp inj, ?_⟩ <;>
      simp only [mergedSet_inr]
    exacts [guessed, moved]
  have linear (r : Str d) : (marks fun i => π (hidden i)) ⬝ᵥ (fun i => r (place i).1) =
      (marks fun i => (place (π (hidden i))).1) ⬝ᵥ r :=
    (marks_combine (fun i => π (hidden i)) fun i => r (place i).1).trans (marks_combine _ r).symm
  have reading := reading_from_coins (z := marks fun i => (place (π (hidden i))).1) (Z := patterns d 27) (b := 132)
    (m := reads) (cap := cap)
    (toss := fun q => coin (withInner ρ fun i => ρ (.inr (inner (π⁻¹ i))), fun i => q.1 (place i).1, q.2))
    (fun q => by rw [coins _ _ _ stillGood, ← linear, ← moved]; rfl) lt (hd ▸ few_patterns.trans (by norm_num))
    (by linarith [mul_le_mul_of_nonneg_left lt.le (Nat.cast_nonneg (α := ℝ) reads)])
  have error : Real.exp (0.13863 * (132 : ℕ) - reads * info p p' / 12) ≤ 0.0129 :=
    calc _ ≤ Real.exp (-1.09) ^ 4 := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
      _ ≤ (1 / expBelow 1.09) ^ 4 := by gcongr; exact exp_neg_le (by norm_num)
      _ ≤ _ := by norm_num [expBelow]
  rw [Law.pr_map]
  exact le_trans (by linarith) (reading.trans (Law.pr_mono _ fun heads best =>
    ⟨bijective_withInner hρ _, guessed, _, moved, not_le.1 few, best⟩))

/-- **The first phase succeeds with probability 0.501**, if its coins are ideal. -/
theorem firstPhase_succeeds {n k L : ℕ} [Fintype τ] (E : (Fin (n + L) → Str k) → Law Bool) (e : Role g (J + 1) m ≃ Fin N)
    (place : Fin m ↪ Fin d × τ) (hg : g = 320) (hN : N = 1368000) (hd : d = 332) (size : Fintype.card τ = 4128)
    (hJ : J < 20736) (le : m ≤ n) (lt : J < L) {x : Finset (Fin N)} (weight : #x = 29) {p p' : ℝ} (p0 : 0 ≤ p) (gap : p < p')
    (low : (hybrid 27 E (J + 1)).pr (· = true) ≤ p) (high : (hybrid 27 E J).pr (· = true) = p')
    {rule : SearchRule} {blocks reads cap : ℕ} (finds : Finds rule blocks (J + 1) p p') (enough : 272 ≤ reads * info p p')
    (room : 1.01 * (reads * p') + 2 ^ 20 ≤ cap) :
    0.501 ≤ (firstPhase e (fun i => (place i).1) rule blocks reads cap fun c =>
      idealCoin 27 E (mergedSet fun s => indicator x (c.1 s)) c.2.1 c.2.2).pr
        fun result => Located (fun i => (place i).1) (indicator x) result.1 result.2 := by
  have rows : g + (1 + (J + 1 + m)) = N := by simpa using Fintype.card_congr e
  have found := finds (randomPartition e) (fun ρ => idealCoin 27 E (mergedSet fun s => indicator x (ρ s)) 0 0)
    (fun ρ => ρ.Bijective ∧ Good 27 (mergedSet fun s => indicator x (ρ s)))
    (fun ρ => Null (mergedSet fun s => indicator x (ρ s))) ?good ?exceptional
    (fun ρ null => by rw [idealCoin_wrong E le (.inl null)]; exact low)
    (fun ρ good => by rw [idealCoin_right E le lt good.2 (dotProduct_zero _)]; exact high.ge)
  case good =>
    refine le_trans (le_of_eq ?_) ((le_pr_good (w := 27) e weight).trans
      (Law.pr_mono_support _ fun ρ mem good => ⟨bijective_of_mem mem, good⟩))
    rw [goodChance, show m + 1 - 27 = 1367653 - (J + 1) by omega, hg, hN]
    generalize 1367653 - (J + 1) = rest
    push_cast
    norm_num
  case exceptional =>
    refine (Law.pr_mono_support _ fun ρ mem h => ⟨fun good => h.1 ⟨bijective_of_mem mem, good⟩, h.2⟩).trans
      ((pr_exceptional_le (w := 27) e weight).trans (le_of_eq ?_))
    rw [exceptionalChance, hg, hN]
    push_cast
    norm_num
  refine le_trans (by norm_num) (mul_le_pr_bind found (b := 0.979 * 0.987) (by norm_num) fun ρ good => ?_)
  refine attempt_succeeds place hd size (by omega) good.1 good.2 (low.trans_lt gap)
    (coin := fun c => idealCoin 27 E (mergedSet fun s => indicator x (c.1 s)) c.2.1 c.2.2)
    (enough.trans (mul_le_mul_of_nonneg_left (info_mono p0 gap low le_rfl) (Nat.cast_nonneg _))) room fun ρ r b good => ?_
  split
  · rw [idealCoin_right E le lt good (by simpa only [mergedSet_inr]), high]
  · rw [idealCoin_wrong E le (.inr (by simpa only [mergedSet_inr]))]

end ConstantNoise.Decoding
