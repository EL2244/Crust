import Mathlib
import Shared.Complexity.Boolean.Compose

/-!
# The usual kinds of gates

What a gate of each kind computes (for lower bounds), and which functions are single gates (for constructions).
-/

noncomputable section

namespace Complexity

open Finset

variable {ι κ : Type} {B : GateSet} {g : Gate} {m : ℕ}

theorem countOnes_eq_card {k : ℕ} (x : Fin k → Bool) : countOnes x = (univ.filter fun i => x i = true).card := by
  rw [card_filter]
  induction k with
  | zero => rfl
  | succ k ih => rw [Fin.sum_univ_succ, ← ih]; simp [countOnes, List.count_cons, Nat.add_comm]

theorem Gate.eq_mk {f : (Fin g.arity → Bool) → Bool} (h : ∀ x, g.fn x = f x) : g = ⟨g.arity, f⟩ :=
  congrArg (Gate.mk _) (funext h)

private theorem xor_eq_true (s b : Bool) : (s ^^ b) = true ↔ b = !s := by cases s <;> cases b <;> simp

theorem countOnes_xor {k : ℕ} (s x : Fin k → Bool) :
    countOnes (fun i => s i ^^ x i) = (univ.filter fun i => x i = !s i).card := by
  simp only [countOnes_eq_card, xor_eq_true]

namespace GateSet

theorem withNegations.of (h : B g) : withNegations B g := ⟨g, h, fun _ => false, false, by simp [Gate.negate]⟩

theorem withNegations.negate (h : withNegations B g) (s t) : withNegations B (g.negate s t) := by
  obtain ⟨g, hg, s', t', rfl⟩ := h
  exact ⟨g, hg, fun i => s' i ^^ s i, t ^^ t', by simp [Gate.negate]⟩

/-- A gate of AC⁰ compares its arguments with a fixed string. -/
theorem andOr_iff : andOr g ↔ ∃ (s : Fin g.arity → Bool) (t : Bool), ∀ x, g.fn x = (t ^^ decide (∀ i, x i = s i)) := by
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, s, t, rfl⟩
    exact ⟨fun i => !s i, t, fun x => congrArg (t ^^ ·) (decide_eq_decide.2 (forall_congr' fun i => xor_eq_true _ _))⟩
  · rintro ⟨s, t, h⟩
    refine ⟨.and g.arity, ⟨_, rfl⟩, fun i => !s i, t, Gate.eq_mk fun x => (h x).trans ?_⟩
    exact congrArg (t ^^ ·) (decide_eq_decide.2 (forall_congr' fun i => by rw [xor_eq_true, Bool.not_not]))

/-- A gate of AC⁰[m] is a gate of AC⁰, or counts modulo `m` where its arguments agree with a fixed string. -/
theorem andOrMod_iff : andOrMod m g ↔ andOr g ∨ ∃ (s : Fin g.arity → Bool) (t : Bool),
    ∀ x, g.fn x = (t ^^ decide (m ∣ (univ.filter fun i => x i = s i).card)) := by
  have key {k : ℕ} (s x : Fin k → Bool) (t : Bool) : (t ^^ decide (countOnes (fun i => s i ^^ x i) % m ≠ 0)) =
      ((!t) ^^ decide (m ∣ (univ.filter fun i => x i = !s i).card)) := by
    rw [countOnes_xor]
    cases t <;> simp [Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨_, ⟨k, rfl | rfl⟩, s, t, rfl⟩
    exacts [.inl ⟨_, ⟨k, rfl⟩, s, t, rfl⟩, .inr ⟨fun i => !s i, !t, fun x => key s x t⟩]
  · rintro (⟨g', ⟨k, e⟩, rest⟩ | ⟨s, t, h⟩)
    · exact ⟨g', ⟨k, .inl e⟩, rest⟩
    · exact ⟨.mod m g.arity, ⟨_, .inr rfl⟩, fun i => !s i, !t,
        Gate.eq_mk fun x => (h x).trans (Eq.trans (by simp only [Bool.not_not]) (key (fun i => !s i) x (!t)).symm)⟩

theorem majority_iff : majority m g ↔ g.arity ≤ m ∧ ∃ (s : Fin g.arity → Bool) (t : Bool),
    ∀ x, g.fn x = (t ^^ decide (g.arity < 2 * (univ.filter fun i => x i = s i).card)) := by
  have key {k : ℕ} (s x : Fin k → Bool) (t : Bool) : (t ^^ decide (k < 2 * countOnes fun i => s i ^^ x i)) =
      (t ^^ decide (k < 2 * (univ.filter fun i => x i = !s i).card)) := by rw [countOnes_xor]
  constructor
  · rintro ⟨_, ⟨k, le, rfl⟩, s, t, rfl⟩
    exact ⟨le, fun i => !s i, t, fun x => key s x t⟩
  · rintro ⟨le, s, t, h⟩
    exact ⟨.majority g.arity, ⟨_, le, rfl⟩, fun i => !s i, t,
      Gate.eq_mk fun x => (h x).trans (Eq.trans (by simp only [Bool.not_not]) (key (fun i => !s i) x t).symm)⟩

theorem threshold_iff : threshold g ↔
    ∃ (w : Fin g.arity → ℤ) (θ : ℤ), ∀ x, g.fn x = decide (θ ≤ ∑ i, if x i then w i else 0) := by
  constructor
  · rintro ⟨k, w, θ, rfl⟩
    exact ⟨w, θ, fun x => decide_eq_decide.2 (iff_of_eq (congrArg (θ ≤ ·) List.sum_ofFn))⟩
  · rintro ⟨w, θ, h⟩
    exact ⟨g.arity, w, θ, Gate.eq_mk fun x => by rw [h, List.sum_ofFn]⟩

/-- **Real weights give no more threshold gates than integer weights.** -/
theorem threshold_iff_real : threshold g ↔
    ∃ (w : Fin g.arity → ℝ) (θ : ℝ), ∀ x, g.fn x = decide (θ ≤ ∑ i, if x i then w i else 0) := by
  rw [threshold_iff]
  constructor
  · rintro ⟨w, θ, h⟩
    exact ⟨fun i => w i, θ, fun x => (h x).trans (decide_eq_decide.2 (by rw [← Int.cast_le (R := ℝ)]; push_cast; rfl))⟩
  · rintro ⟨w, θ, h⟩
    -- Scale until every sum below the threshold misses it by more than the arity, and round up.
    let gap (x : Fin g.arity → Bool) : ℝ := θ - ∑ i, if x i then w i else 0
    obtain ⟨M, hM⟩ := (Set.finite_range fun x => g.arity / gap x).bddAbove
    obtain ⟨N, pos, big⟩ : ∃ N : ℝ, 0 < N ∧ M < N := ⟨|M| + 1, by positivity, by linarith [le_abs_self M]⟩
    refine ⟨fun i => ⌈N * w i⌉, ⌈N * θ⌉, fun x => (h x).trans (decide_eq_decide.2 ?_)⟩
    rw [Int.ceil_le]
    push_cast
    have lower : N * (∑ i, if x i then w i else 0) ≤ ∑ i, if x i then (⌈N * w i⌉ : ℝ) else 0 := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by split_ifs; exacts [Int.le_ceil _, by simp]
    have upper : (∑ i, if x i then (⌈N * w i⌉ : ℝ) else 0) ≤ ∑ i, (N * (if x i then w i else 0) + 1) :=
      sum_le_sum fun i _ => by split_ifs; exacts [(Int.ceil_lt_add_one _).le, by simp]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at upper
    refine ⟨fun le => (mul_le_mul_of_nonneg_left le pos.le).trans lower, fun le => not_lt.1 fun lt => ?_⟩
    have := (div_lt_iff₀ (sub_pos.2 lt)).1 ((hM ⟨x, rfl⟩).trans_lt big)
    linarith

theorem deMorgan.binary (h : deMorgan g) : binary g := by obtain ⟨_, rfl, s, t, rfl⟩ := h; exact le_refl 2
theorem deMorgan.andOr (h : deMorgan g) : andOr g := let ⟨g', e, rest⟩ := h; ⟨g', ⟨2, e⟩, rest⟩
theorem monotone.binary (h : monotone g) : binary g := by rcases h with rfl | rfl <;> exact le_refl 2
theorem andOr.andOrMod (h : andOr g) : andOrMod m g := andOrMod_iff.2 (.inl h)
theorem majority.mono {m' : ℕ} (h : majority m g) (le : m ≤ m') : majority m' g :=
  majority_iff.2 ((majority_iff.1 h).imp_left (·.trans le))

end GateSet

/-! ## Single gates -/

section
variable [Fintype κ]

private theorem of_gate {f : (κ → Bool) → Bool} (h : B ⟨Fintype.card κ, fun x => f fun k => x (Fintype.equivFin κ k)⟩) :
    InSizeDepth B f 1 1 := ((InSizeDepth.gate h).rename (Fintype.equivFin κ).symm).congr (by simp)

private theorem card_agree (x : Fin (Fintype.card κ) → Bool) (s : κ → Bool) :
    (univ.filter fun k => x (Fintype.equivFin κ k) = s k).card =
      (univ.filter fun i => x i = s ((Fintype.equivFin κ).symm i)).card := card_equiv (Fintype.equivFin κ) (by simp)

/-- An AND of literals, possibly negated. -/
theorem inSizeDepth_forall (s : κ → Bool) (t : Bool) : InSizeDepth .andOr (fun y => t ^^ decide (∀ k, y k = s k)) 1 1 :=
  of_gate (GateSet.andOr_iff.2 ⟨fun i => s ((Fintype.equivFin κ).symm i), t, fun _ => congrArg (t ^^ ·)
    (decide_eq_decide.2 ((Fintype.equivFin κ).forall_congr (by simp)))⟩)

/-- An OR of literals. -/
theorem inSizeDepth_exists (s : κ → Bool) : InSizeDepth .andOr (fun y => decide (∃ k, y k = s k)) 1 1 :=
  (inSizeDepth_forall (fun k => !s k) true).congr fun y => by rw [Bool.eq_iff_iff]; simp

/-- Whether the number of true literals is a multiple of `m`, possibly negated. -/
theorem inSizeDepth_dvd (m : ℕ) (s : κ → Bool) (t : Bool) :
    InSizeDepth (.andOrMod m) (fun y => t ^^ decide (m ∣ (univ.filter fun k => y k = s k).card)) 1 1 :=
  of_gate (GateSet.andOrMod_iff.2 (.inr ⟨fun i => s ((Fintype.equivFin κ).symm i), t, fun x =>
    congrArg (fun n => t ^^ decide (m ∣ n)) (card_agree x s)⟩))

/-- The majority of literals, possibly negated. -/
theorem inSizeDepth_majority (le : Fintype.card κ ≤ m) (s : κ → Bool) (t : Bool) : InSizeDepth (.majority m)
    (fun y => t ^^ decide (Fintype.card κ < 2 * (univ.filter fun k => y k = s k).card)) 1 1 :=
  of_gate (GateSet.majority_iff.2 ⟨le, fun i => s ((Fintype.equivFin κ).symm i), t, fun x =>
    congrArg (fun n => t ^^ decide (Fintype.card κ < 2 * n)) (card_agree x s)⟩)

/-- Whether at least `θ` literals are true. -/
theorem inSizeDepth_atLeast (le : 2 * Fintype.card κ + 1 ≤ m) (s : κ → Bool) (θ : ℕ) :
    InSizeDepth (.majority m) (fun y => decide (θ ≤ (univ.filter fun k => y k = s k).card)) 1 1 := by
  obtain ⟨a, b, ha, hb⟩ : ∃ a b, a = Fintype.card κ + 1 - θ ∧ a + b = Fintype.card κ + 1 :=
    ⟨_, min θ (Fintype.card κ + 1), rfl, by omega⟩
  refine ((inSizeDepth_majority (κ := κ ⊕ Fin a ⊕ Fin b) (m := m) (by simp; omega) (Sum.elim s fun _ => true) false).subst
    (Sum.map id Sum.isLeft)).congr fun y => ?_
  have := card_le_univ (univ.filter fun k => y k = s k)
  have count : (univ.filter fun k : κ ⊕ Fin a ⊕ Fin b => (k.map id Sum.isLeft).elim y id = k.elim s fun _ => true).card =
      (univ.filter fun k => y k = s k).card + a := by
    rw [card_filter, card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) rfl (by simp)
  rw [Bool.false_xor, decide_eq_decide, count]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- A threshold of real weights. -/
theorem inSizeDepth_threshold (w : κ → ℝ) (θ : ℝ) :
    InSizeDepth .threshold (fun y => decide (θ ≤ ∑ k, if y k then w k else 0)) 1 1 :=
  of_gate (GateSet.threshold_iff_real.2 ⟨fun i => w ((Fintype.equivFin κ).symm i), θ, fun _ =>
    congrArg (fun r => decide (θ ≤ r)) (Fintype.sum_equiv (Fintype.equivFin κ) _ _ (by simp))⟩)

variable {F : (ι → Bool) → κ → Bool} {s d : ℕ}

theorem InSizeDepth.all (h : ∀ k, InSizeDepth B (fun x => F x k) s d) (hB : ∀ g, GateSet.andOr g → B g := by exact fun _ => id) :
    InSizeDepth B (fun x => decide (∀ k, F x k = true)) (Fintype.card κ * s + 1) (d + 1) :=
  (((inSizeDepth_forall (fun _ => true) false).mono_gates hB).comp (.pi h)).congr (by simp)

theorem InSizeDepth.any (h : ∀ k, InSizeDepth B (fun x => F x k) s d) (hB : ∀ g, GateSet.andOr g → B g := by exact fun _ => id) :
    InSizeDepth B (fun x => decide (∃ k, F x k = true)) (Fintype.card κ * s + 1) (d + 1) :=
  ((inSizeDepth_exists fun _ => true).mono_gates hB).comp (.pi h)

end

/-! ## Gates of two arguments -/

variable {f f' : (ι → Bool) → Bool} {s s' d : ℕ}

theorem InSizeDepth.op (op : Bool → Bool → Bool) (hf : InSizeDepth .binary f s d) (hf' : InSizeDepth .binary f' s' d) :
    InSizeDepth .binary (fun x => op (f x) (f' x)) (s + s' + 1) (d + 1) :=
  (InSizeDepth.gate (B := .binary) (g := ⟨2, fun y => op (y 0) (y 1)⟩) (le_refl 2)).comp
    ((MapInSizeDepth.sumElim hf hf').reindex fun i : Fin 2 => if i = 0 then .inl () else .inr ())

theorem InSize.op (op : Bool → Bool → Bool) (hf : InSize .binary f s) (hf' : InSize .binary f' s') :
    InSize .binary (fun x => op (f x) (f' x)) (s + s' + 1) :=
  (InSizeDepth.op op (hf.depth.mono le_rfl (le_max_left s s')) (hf'.depth.mono le_rfl (le_max_right s s'))).size

/-- A gate of at most two arguments is a constant or an operation on two of them. -/
theorem GateSet.binary.cases (h : GateSet.binary g) :
    (∃ b, ∀ x, g.fn x = b) ∨ ∃ (op : Bool → Bool → Bool) (a b : Fin g.arity), ∀ x, g.fn x = op (x a) (x b) := by
  obtain ⟨_ | k, fn⟩ := g
  · exact .inl ⟨fn nofun, fun x => congrArg fn (funext nofun)⟩
  · refine .inr ⟨fun u v => fn fun i => if i.val = 0 then u else v, (0 : Fin (k + 1)), Fin.last k,
      fun x => congrArg fn (funext fun (i : Fin (k + 1)) => ?_)⟩
    have : k + 1 ≤ 2 := h
    split_ifs <;> exact congrArg x (Fin.ext (by simp only [Fin.val_zero, Fin.val_last]; omega))

/-- Induction on the depth of a circuit whose gates have two arguments. -/
theorem InSizeDepth.binary_induction (hf : InSizeDepth .binary f s d) {P : ℕ → ((ι → Bool) → Bool) → Prop}
    (input : ∀ h i, P h fun x => x i) (const : ∀ h b, P h fun _ => b)
    (op : ∀ h (op : Bool → Bool → Bool) u v, P h u → P h v → P (h + 1) fun x => op (u x) (v x)) : P d f :=
  hf.induction input const fun h g u hg ih => by
    rcases hg.cases with ⟨b, e⟩ | ⟨o, a, b, e⟩ <;> simp only [e]
    exacts [const _ b, op h o _ _ (ih a) (ih b)]

end Complexity
