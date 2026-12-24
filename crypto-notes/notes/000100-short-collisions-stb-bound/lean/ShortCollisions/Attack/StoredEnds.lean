import ShortCollisions.Attack.Chains
import ShortCollisions.Attack.Knowing
import ShortCollisions.MerkleDamgard.Graph
import Shared.LinearAlgebra.Logb

/-!
# `T` tries at `S B` values

This is the attack of the paper's introduction, as far as it is common to both constructions. Store the ends of `k` chains of `b`
points. Given the salt, start `w` walks, and follow each far enough to reach the end of any chain that it meets in its first `b` steps.
-/

noncomputable section
namespace ShortCollisions.Attack
open Real Fintype MD

variable {V Block : Type} {S T B : ℕ}

theorem exists_numbering (α : Type) [Fintype α] [Nonempty α] : ∃ e : ℕ → α, Set.InjOn e (Set.Iio (card α)) :=
  Set.exists_injOn_iff_injective.2 ⟨_, ((equivFin α).trans Fin.equivSubtype).symm.injective⟩

/-- What is stored is a collision, or the same point twice if there is none. -/
theorem exists_best_pair {α β : Type} [Nonempty α] (f : α → β) : ∃ p : α × α, f p.1 = f p.2 ∧ (¬f.Injective → p.1 ≠ p.2) := by
  by_cases inj : f.Injective
  · exact ⟨(Classical.arbitrary α, Classical.arbitrary α), rfl, fun h => (h inj).elim⟩
  · obtain ⟨x, x', same, ne⟩ := Function.not_injective_iff.1 inj
    exact ⟨(x, x'), same, fun _ => ne⟩

variable [Nonempty V]

/-- Each chain that starts at the salt is a walk of queried edges. -/
theorem reaches_point (H : V × Block → V) (a : V) (zero : Block) (first : ℕ → Block) {b j i : ℕ} (time : b * j + b ≤ T) (lt : i < b) :
    Reaches H ((chains (·, zero) (a, first ·) b).Asks H T) (i + 1) a (point (chains (·, zero) (a, first ·) b) H (b * j + i)) := by
  have edge (i) (lt : i < b) := Reaches.edge (H := H) (G := (chains (·, zero) (a, first ·) b).Asks H T) ⟨b * j + i, by omega, rfl⟩
  induction i with
  | zero =>
    have tail : ((chains (·, zero) (a, first ·) b).query H (b * j + 0)).1 = a := by rw [query_chains]; simp
    have last := edge 0 lt
    rwa [tail] at last
  | succ i ih =>
    have tail : ((chains (·, zero) (a, first ·) b).query H (b * j + (i + 1))).1 =
        point (chains (·, zero) (a, first ·) b) H (b * j + i) := by
      rw [query_chains, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, ite_eq_right i.succ_ne_zero]; rfl
    exact (ih (by omega)).trans (tail ▸ edge (i + 1) lt)

variable [Fintype V] [Fintype Block] [Nonempty Block] {μ : Law (V × Block → V)}

variable (μ T B) in
/-- One can store `k` vertices so that, with probability `p`, `T` queries find a walk from the salt to one of them that leaves room
for a last block. -/
def FindsStored (k : ℕ) (p : ℝ) : Prop := ∃ (ends : (V × Block → V) → Fin k → V) (online : V → Strategy (V × Block) V Unit),
  ∀ a, p ≤ μ.pr fun H => ∃ j, Reaches H ((online a).Asks H T) (B - 1) a (ends H j)

/-- With `k` chains of `b` points and `w` walks of `2 b` steps, there are `b w` tries at `b k` values. -/
theorem NearlyUniform.walks_meet_chains (near : NearlyUniform μ) {k k' w b : ℕ} (space : k ≤ k') (time : 2 * b * w ≤ T)
    (length : 2 * b ≤ B) (starts : k ≤ card V) (blocks : w + 2 ≤ card Block) (sparse : 4 * ((b + b * w) * (b * (k + w))) ≤ card V) :
    FindsStored T B μ k' (b * k * (b * w) / card V / 4) := by
  obtain ⟨vertex, vertex_inj⟩ := exists_numbering V
  obtain ⟨block, block_inj⟩ := exists_numbering Block
  -- The chains start with block one, the walks with later blocks, and all go on with block zero.
  refine ⟨fun H j => (fun v => H (v, block 0))^[b - 1] (H (vertex j, block 1)),
    fun a => chains (·, block 0) (fun j => (a, block (j + 2))) (2 * b), fun a => ?_⟩
  have sep : Separate (·, block 0) (fun j => if j < k then (vertex j, block 1) else (a, block (j - k + 2))) (k + w) := by
    refine ⟨Prod.mk_left_injective _, fun i (hi : i < _) j (hj : j < _) (same : ite .. = ite ..) => ?_, fun j hj v same => ?_⟩ <;>
      split_ifs at same
    · exact vertex_inj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (Prod.mk.inj same).1
    all_goals have := block_inj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (Prod.mk.inj same).2; omega
  refine (near.le_pr_meet sep sparse).trans (Law.pr_mono _ ?_)
  -- A walk that meets a chain follows it to its end.
  rintro H ⟨j, hj, i, hi, j', hj', i', hi', met⟩
  simp only [ite_eq_left hj, ite_eq_right (Nat.not_lt.2 (k.le_add_right j')), Nat.add_sub_cancel_left] at met
  have walk := reaches_point (T := T) H a (block 0) (fun j => block (j + 2)) (b := 2 * b) (j := j') (i := b - 1 - i + i')
    ((Nat.mul_le_mul_left (2 * b) (Nat.succ_le_of_lt hj')).trans time) (by omega)
  rw [point_chains _ (by omega), Function.iterate_add_apply, met, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at walk
  exact ⟨⟨j, hj.trans_le space⟩, walk.of_le (by omega)⟩

/-- **The attack with chains.** Take `b = B / 2` and `w = T / B`. -/
theorem NearlyUniform.findsStored (near : NearlyUniform μ) (hB : 2 ≤ B) (hBT : B ≤ T) (slow : 4 * T ^ 2 ≤ card V)
    (blocks : 4 * T ^ 2 ≤ card Block) (k : ℕ) : FindsStored T B μ k (min 1 (k * T * B / card V : ℝ) / 2 ^ 10) := by
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  have area : T * B ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left T hBT
  have area_pos : T ≤ T * B := Nat.le_mul_of_pos_right T (by omega)
  -- As many chains as can be stored, but not so many that they are sure to be hit.
  obtain ⟨n, space, few, many⟩ : ∃ n ≤ k, n * (4 * (T * B)) ≤ card V ∧ (card V ≤ 8 * (n * (T * B)) ∨ n = k) := by
    obtain fits | full := le_total k (card V / (4 * (T * B)))
    · exact ⟨k, le_rfl, Nat.mul_le_of_le_div _ _ _ fits, .inr rfl⟩
    · refine ⟨_, full, Nat.div_mul_le_self _ _, .inl ?_⟩
      linarith [Nat.lt_mul_div_succ (card V) (show 0 < 4 * (T * B) by omega),
        Nat.le_mul_of_pos_right (T * B) (Nat.div_pos (show 4 * (T * B) ≤ card V by omega) (by omega))]
  -- With these lengths the walks fit in `T` queries, and the chains are sparse.
  obtain ⟨b, b_pos, b_le, le_b⟩ : ∃ b, 1 ≤ b ∧ 2 * b ≤ B ∧ B ≤ 3 * b := ⟨B / 2, by omega⟩
  obtain ⟨w, w_pos, w_le, le_w⟩ : ∃ w, 1 ≤ w ∧ B * w ≤ T ∧ T < B * w + B :=
    ⟨T / B, Nat.div_pos hBT (by omega), Nat.mul_div_le T B, Nat.lt_mul_div_succ T (by omega)⟩
  have time : 2 * (b * w) ≤ T := by linarith [Nat.mul_le_mul_right w b_le]
  have busy : T ≤ 6 * (b * w) := by linarith [Nat.mul_le_mul_right w le_b, Nat.le_mul_of_pos_right B w_pos]
  have sparse : 4 * ((b + b * w) * (b * (n + w))) ≤ card V := by
    have h₁ : b + b * w ≤ T := by linarith [Nat.le_mul_of_pos_right b w_pos]
    have h₂ : 2 * (b * (n + w)) ≤ B * n + T := by linarith [Nat.mul_le_mul_right n b_le]
    linarith [Nat.mul_le_mul h₁ h₂]
  obtain ⟨ends, online, found⟩ := near.walks_meet_chains (T := T) space (by linarith) b_le
    ((Nat.le_mul_of_pos_right n (by omega)).trans few) (by have := Nat.le_mul_of_pos_left w b_pos; omega) sparse
  refine ⟨ends, online, fun a => le_trans ?_ (found a)⟩
  -- Rounding `b` and `w` loses only a constant factor.
  have pairs : 8 * (n * (T * B)) ≤ 2 ^ 8 * (b * n * (b * w)) := by
    linarith [Nat.mul_le_mul_left n (Nat.mul_le_mul busy le_b), Nat.zero_le (b * n * (b * w))]
  suffices min 1 (k * T * B / card V : ℝ) ≤ 2 ^ 8 * (b * n * (b * w)) / card V by linear_combination this / 1024
  obtain full | rfl := many
  · exact (min_le_left _ _).trans ((one_le_div pos).2 (by exact_mod_cast full.trans pairs))
  · have tries : n * T * B ≤ 8 * (n * (T * B)) := by rw [Nat.mul_assoc]; omega
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (by exact_mod_cast tries.trans pairs) pos.le)

/-- **The better of the birthday attack and the table**, when each stored collision takes `3 lg Z` bits. -/
theorem le_of_birthday_of_table {N n Z : ℕ} {p : ℝ} (hBT : B ≤ T) (pos : 0 < n) (le : n ≤ N) (two : 2 ≤ Z)
    (birthday : min 1 (T ^ 2 / n : ℝ) / 2 ^ 6 ≤ p)
    (table : 2 ^ 10 * T ^ 2 ≤ n → ∀ k : ℕ, (Z ^ 3) ^ k ≤ 2 ^ S → min 1 (k * T * B / N : ℝ) / 2 ^ 11 - 1 / N ≤ p) (hT : 1 ≤ T) :
    min 1 ((S * T * B / N + T ^ 2 / n) / lg Z) / 2 ^ 20 ≤ p := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have hZ : (2 : ℝ) ≤ Z := by exact_mod_cast two
  have hl : 1 ≤ lg Z := one_le_logb one_lt_two hZ
  have le_one := min_le_left 1 ((S * T * B / N + T ^ 2 / n) / lg Z)
  -- Either the birthday attack has a constant probability, or there are few enough queries for the table.
  obtain fast | slow := le_total n (2 ^ 10 * T ^ 2)
  · have : 1 / 2 ^ 10 ≤ min 1 (T ^ 2 / n : ℝ) :=
      le_min (by norm_num) (by rw [div_le_div_iff₀ (by norm_num) hn, one_mul, mul_comm]; exact_mod_cast fast)
    linarith
  rw [min_eq_right ((div_le_one hn).2 (by exact_mod_cast (by omega : T ^ 2 ≤ n)))] at birthday
  have absorbed {x : ℕ} (small : x ≤ T ^ 2) : (x / N : ℝ) ≤ T ^ 2 / n :=
    div_le_div₀ (by positivity) (by exact_mod_cast small) hn (Nat.cast_le.2 le)
  have exception := absorbed (Nat.one_le_pow 2 T hT)
  have rounding := absorbed (x := T * B) (by rw [sq]; exact Nat.mul_le_mul_left T hBT)
  push_cast at exception rounding
  -- Store as many collisions as fit. The birthday term makes up for the rounding.
  obtain ⟨k, fits, full⟩ : ∃ k : ℕ, k ≤ S / lg Z / 3 ∧ S / lg Z / 3 < k + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have stored := table slow k <| by
    rw [div_div, le_div_iff₀ (by positivity)] at fits
    exact_mod_cast (logb_le_iff_le_pow one_lt_two (by positivity : 0 < ((Z : ℝ) ^ 3) ^ k)).1
      (by rw [logb_pow, logb_pow]; push_cast; linarith)
  have nonneg : (0 : ℝ) ≤ T ^ 2 / n := by positivity
  have split : min 1 ((S * T * B / N + T ^ 2 / n) / lg Z) ≤ 3 * (k * T * B / N) + 4 * (T ^ 2 / n) :=
    (min_le_right _ _).trans (by linear_combination div_le_self nonneg hl + 3 * (T * B / N : ℝ) * full.le + 3 * rounding)
  obtain e | e := min_choice 1 (k * T * B / N : ℝ) <;> rw [e] at stored <;> linarith

end ShortCollisions.Attack
