import ThresholdCircuits.Geometry.Cutwidth
import ThresholdCircuits.Reductions.Loads

/-!
# Uncrossing makes every load thin

Put the points around a circle, and uncross two chords as long as both are heavy. A chord that spans `i` of the `k`
sides has the potential `i (k - i)`, and every uncrossing lowers the total. So the process ends before the extra wires
matter, and what remains is a noncrossing load with a few more wires.
-/

noncomputable section

namespace ThresholdCircuits

open Geometry

variable {V : Type} [DecidableEq V] {ε : ℝ} {w Δ Δ' K R : ℕ} {num : V → ℕ}

@[simp] theorem degree_add (y y' : Load V) (v : V) : degree (y + y') v = degree y v + degree y' v := by
  simp only [degree, Multiset.countP_add]
  omega

@[simp] theorem degree_nsmul (n : ℕ) (y : Load V) (v : V) : degree (n • y) v = n * degree y v := by
  simp only [degree, Multiset.countP_nsmul, mul_add]

theorem degree_cons (e : V × V) (y : Load V) (v : V) :
    degree (e ::ₘ y) v = (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) + degree y v := by
  simp only [degree, Multiset.countP_cons]
  ring

theorem degree_le_card (y : Load V) (v : V) : degree y v ≤ 2 * y.card :=
  (Nat.add_le_add (Multiset.countP_le_card ..) (Multiset.countP_le_card ..)).trans (by omega)

theorem CanThin.of_map {f : V × V → V × V} (hf : ∀ e, f e = e ∨ f e = (e.2, e.1)) {y τ : Load V}
    (h : CanThin ε w Δ K (τ + y.map f)) : CanThin ε w Δ K (τ + y) := by
  induction y using Multiset.induction_on generalizing τ with
  | empty => exact h
  | cons e y ih =>
    rw [Multiset.map_cons, ← Multiset.singleton_add, ← add_assoc] at h
    have := ih h
    rw [add_right_comm] at this
    rw [← Multiset.singleton_add, ← add_assoc, add_right_comm]
    rcases hf e with eq | eq <;> rw [eq] at this
    · exact this
    · exact .flip _ _ _ this

variable [Fintype V]

/-- The potential of a chord. -/
def Geometry.potential (num : V → ℕ) (u v : V) : ℝ := (num v - num u) * (Fintype.card V - (num v - num u))

omit [DecidableEq V] in
/-- Both ways of uncrossing two chords lower the potential. -/
theorem Geometry.potential_uncross {a b c d : V} (ha : 0 < num a) (ab : num a < num b) (bc : num b < num c)
    (cd : num c < num d) (hd : num d ≤ Fintype.card V) :
    potential num a b + potential num c d + 1 ≤ potential num a c + potential num b d ∧
      potential num a d + potential num b c + 1 ≤ potential num a c + potential num b d := by
  have gap {m n : ℕ} (lt : m < n) : (1 : ℝ) ≤ n - m := le_sub_iff_add_le'.2 (by exact_mod_cast lt)
  have around := gap (show num d < Fintype.card V + num a by omega)
  rw [Nat.cast_add] at around
  simp only [potential]
  exact ⟨by linarith [one_le_mul_of_one_le_of_one_le (gap bc) around],
    by linarith [one_le_mul_of_one_le_of_one_le (gap ab) (gap cd)]⟩

/-- If no two heavy chords cross, then the load is thin, because the light chords hold only a few wires. -/
theorem Geometry.isThin_of_light_crossings {y : Load V} (inj : num.Injective)
    (range : ∀ v, 0 < num v ∧ num v ≤ Fintype.card V) (forward : ∀ e ∈ y, num e.1 ≤ num e.2)
    (cross : ∀ a b c d, num a < num b ∧ num b < num c ∧ num c < num d → w ≤ y.count (a, c) → y.count (b, d) < w)
    (low : ∀ v, degree y v ≤ Δ) (x : Load V)
    (room : 2 * Δ * (Nat.log 2 (Fintype.card V) + 1) + Fintype.card (V × V) * w + x.card ≤ K) : IsThin K (y + x) := by
  obtain ⟨heavy, light, hheavy, hlight, eq⟩ : ∃ heavy light : Load V,
      (∀ e ∈ heavy, w ≤ y.count e) ∧ (∀ e, light.count e ≤ w) ∧ heavy + light = y :=
    ⟨y.filter (w ≤ y.count ·), _, fun e he => (Multiset.mem_filter.1 he).2,
      fun e => by rw [Multiset.count_filter]; split_ifs <;> omega, Multiset.filter_add_not ..⟩
  have : light.card ≤ Fintype.card (V × V) * w := by
    rw [← Multiset.sum_count_eq_card fun e _ => Finset.mem_univ e]
    exact Finset.sum_le_card_nsmul _ _ _ fun e _ => hlight e
  subst eq
  rw [add_assoc]
  exact isThin_of_noncrossing (Δ := Δ) inj range (fun e he => forward e (Multiset.mem_add.2 (.inl he)))
    (fun e he e' he' order => not_le.2 (cross e.1 e'.1 e.2 e'.2 order (hheavy e he)) (hheavy e' he'))
    (fun v => le_trans (by simp) (low v)) _ (by rw [Multiset.card_add]; omega)

/-- The chords `y` are still being uncrossed, and `x` collects the extra wires. -/
theorem canThin_of_potential (inj : num.Injective) (range : ∀ v, 0 < num v ∧ num v ≤ Fintype.card V) (ε0 : 0 < ε)
    (w1 : 1 ≤ w) (degrees : Δ + 2 * R ≤ Δ')
    (room : 2 * Δ * (Nat.log 2 (Fintype.card V) + 1) + Fintype.card (V × V) * w + R ≤ K) (n : ℕ) (y x : Load V)
    (forward : ∀ e ∈ y, num e.1 ≤ num e.2) (low : ∀ v, degree y v ≤ Δ) (steps : len (potential num) y < n)
    (budget : x.card + ε * len (potential num) y ≤ R) : CanThin ε w Δ' K (y + x) := by
  have nonneg {y : Load V} (forward : ∀ e ∈ y, num e.1 ≤ num e.2) : 0 ≤ len (potential num) y := by
    simpa using len_le_len (ρ := fun _ _ => 0) (ρ' := potential num) fun e he =>
      mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (forward e he)))
        (sub_nonneg.2 ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (range e.2).2)))
  induction n generalizing y x with
  | zero => exact (not_lt.2 (nonneg forward) (by simpa using steps)).elim
  | succ n ih => ?_
  have few : x.card ≤ R := Nat.cast_le (α := ℝ) |>.1 (by linarith [mul_nonneg ε0.le (nonneg forward)])
  have bounded (v : V) : degree (y + x) v ≤ Δ' := by have := low v; have := degree_le_card x v; rw [degree_add]; omega
  by_cases! cross : ∃ a b c d, (num a < num b ∧ num b < num c ∧ num c < num d) ∧ w ≤ y.count (a, c) ∧ w ≤ y.count (b, d)
  · obtain ⟨a, b, c, d, ⟨ab, bc, cd⟩, ac, bd⟩ := cross
    obtain ⟨rest, rfl⟩ : ∃ rest, y = w • {(a, c), (b, d)} + rest := by
      refine Multiset.le_iff_exists_add.1 (Multiset.le_iff_count.2 fun e => ?_)
      rw [Multiset.count_nsmul, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      split_ifs with h₁ h₂ h₂
      · exact (ab.ne (congrArg (num ·.1) (h₂.symm.trans h₁))).elim
      · simpa [h₁] using bd
      · simpa [h₂] using ac
      · simp
    obtain ⟨π, rfl, rfl, rfl, rfl⟩ : ∃ π : Fin 4 → V, π 0 = a ∧ π 1 = b ∧ π 2 = c ∧ π 3 = d :=
      ⟨![a, b, c, d], rfl, rfl, rfl, rfl⟩
    have start : w • {(π 0, π 2), (π 1, π 3)} + rest + x = rest + x + push π (w • {(0, 2), (1, 3)}) := by
      rw [push_nsmul, add_assoc, add_comm]; rfl
    rw [start] at bounded ⊢
    refine .step _ π bounded ?_
    rintro _ ⟨j, le, extra, small, rfl⟩
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨one, other⟩ := potential_uncross (range _).1 ab bc cd (range _).2
    have drop : len (potential num) (j • {(π 0, π 1), (π 2, π 3)} + j' • {(π 0, π 3), (π 1, π 2)} + rest) +
        (j + j' : ℕ) ≤ len (potential num) ((j + j') • {(π 0, π 2), (π 1, π 3)} + rest) := by
      simp only [len_add, len_nsmul, Multiset.insert_eq_cons, len_cons, len_singleton, Nat.cast_add]
      linarith [mul_le_mul_of_nonneg_left one j.cast_nonneg, mul_le_mul_of_nonneg_left other j'.cast_nonneg]
    convert ih (j • {(π 0, π 1), (π 2, π 3)} + j' • {(π 0, π 3), (π 1, π 2)} + rest) (x + push π extra) (fun e he => ?_)
      (fun v => le_of_eq_of_le ?_ (low v)) ?_ ?_ using 1
    · simp only [push_add, push_nsmul, Multiset.insert_eq_cons, push_cons, push_singleton, Nat.add_sub_cancel_left]
      abel
    · simp only [Multiset.mem_add, Multiset.mem_nsmul, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at he
      rcases he with (⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩) | he
      exacts [ab.le, cd.le, (ab.trans (bc.trans cd)).le, bc.le, forward e (Multiset.mem_add.2 (.inr he))]
    · simp only [degree_add, degree_nsmul, Multiset.insert_eq_cons, ← Multiset.cons_zero, degree_cons]
      ring
    · rw [Nat.cast_succ] at steps
      linarith [(Nat.one_le_cast (α := ℝ)).2 w1]
    · rw [Multiset.card_add, card_push, Nat.cast_add]
      linarith [mul_le_mul_of_nonneg_left drop ε0.le]
  · exact .done bounded (isThin_of_light_crossings inj range forward cross low x (by omega))

/-- **Uncrossing makes every load thin.** -/
theorem uncrossingMakesThin : UncrossingMakesThin := by
  refine ⟨4, fun V _ _ σ d low => ?_⟩
  obtain ⟨num, inj, range⟩ : ∃ num : V → ℕ, num.Injective ∧ ∀ v, 0 < num v ∧ num v ≤ Fintype.card V :=
    ⟨fun v => Fintype.equivFin V v + 1, fun u v eq => (Fintype.equivFin V).injective (Fin.ext (Nat.succ.inj eq)),
      fun v => ⟨Nat.succ_pos _, (Fintype.equivFin V v).2⟩⟩
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt one_pos (σ.card * Fintype.card V ^ 2 : ℝ)
  refine ⟨ε, ε0, fun w w1 => ⟨Fintype.card (V × V) * w, fun r large => ?_⟩⟩
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · obtain rfl : σ = 0 := Multiset.eq_zero_of_forall_notMem fun e he => by
      obtain ⟨_, rfl⟩ := Multiset.exists_cons_of_mem he
      simpa [degree_cons] using low e.1
    exact .done (by simp [degree]) ⟨num, inj, by simp⟩
  obtain ⟨f, either, forward⟩ : ∃ f : V × V → V × V, (∀ e, f e = e ∨ f e = (e.2, e.1)) ∧
      ∀ e, num (f e).1 ≤ num (f e).2 :=
    ⟨fun e => if num e.1 ≤ num e.2 then e else (e.2, e.1), fun e => by dsimp only; split_ifs <;> simp,
      fun e => by dsimp only; split_ifs with h; exacts [h, Nat.le_of_not_le h]⟩
  have same (y : Load V) (v : V) : degree (y.map f) v = degree y v := by
    induction y using Multiset.induction_on with
    | empty => rfl
    | cons e y ih => rcases either e with eq | eq <;> simp only [Multiset.map_cons, degree_cons, eq, ih]; ring
  obtain ⟨n, steps⟩ := exists_nat_gt (len (potential num) ((r • σ).map f))
  have le := Nat.le_mul_of_pos_right r pos
  rw [← zero_add (r • σ)]
  refine .of_map either ?_
  rw [add_comm (0 : Load V)]
  refine canThin_of_potential (Δ := r * d) (R := r) inj range ε0 w1 (by linarith)
    (by linarith [Nat.zero_le (r * d * Nat.log 2 (Fintype.card V))]) n _ 0
    (Multiset.forall_mem_map_iff.2 fun e _ => forward e)
    (fun v => by rw [same, degree_nsmul]; exact Nat.mul_le_mul_left r (low v)) steps ?_
  have total := len_le_len (ρ := potential num) (ρ' := fun _ _ => (Fintype.card V : ℝ) ^ 2) (y := (r • σ).map f)
    fun e _ => by
    rw [potential]
    linarith [sq_nonneg (Fintype.card V - 2 * (num e.2 - num e.1) : ℝ), sq_nonneg (Fintype.card V : ℝ)]
  rw [len_const, Multiset.card_map, Multiset.card_nsmul, Nat.cast_mul] at total
  rw [Multiset.card_zero, Nat.cast_zero]
  linarith [mul_le_mul_of_nonneg_left total ε0.le, mul_le_mul_of_nonneg_left small.le r.cast_nonneg]

end ThresholdCircuits
