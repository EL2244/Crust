import LossyFunctions.Setting.Efficient
import Shared.Complexity.Classes.Recognized

/-!
# Where worst-case hardness comes from

A circuit that solved all instances of size `s`, for infinitely many `s`, would solve those of size `poly(n)` for
infinitely many `n`. So a problem is hard in the worst case if it is hard on average, or if a hard problem reduces to
it.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Shared

variable {α β : Type} [Coded α] [Coded β] {A : PromiseProblem α} {B : PromiseProblem β} {s : ℕ → ℕ}

theorem fit_input {s t : ℕ} {a : α} (short : codeLength a ≤ s) : fit t (input s a) = input t a := by
  funext j
  rw [fit_apply]
  split_ifs with lt
  · rfl
  · simp [input, List.getElem?_eq_none (short.trans (not_lt.1 lt))]

/-- It is enough to be hard at the sizes `s n` of one polynomial. Here `Solves s S` says that an attacker of size `S`
solves the instances of size at most `s`. -/
theorem hard_of_sizes {Solves : ℕ → ℕ → Prop} (mono : ∀ {s t S T}, Solves t S → s ≤ t → S ≤ T → Solves s T)
    (hs : PolyBounded s) (h : ∀ c, ∀ᶠ n in atTop, ¬ Solves (s n) (n ^ c)) : ∀ c, ∀ᶠ t in atTop, ¬ Solves t (t ^ c) := by
  intro c
  obtain ⟨d, bound⟩ := polyBounded_iff_eventually.1 hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (bound.and (h (2 * (d + 1) * c)))
  filter_upwards [eventually_ge_atTop ((N + 2) ^ (d + 1))] with t large solves
  have below := Nat.pow_nthRoot_le (n := d + 1) (a := t) (.inl d.succ_ne_zero)
  have above := Nat.lt_pow_nthRoot_add_one (n := d + 1) d.succ_ne_zero t
  have long := (Nat.le_nthRoot_iff (n := d + 1) d.succ_ne_zero).2 large
  generalize Nat.nthRoot (d + 1) t = n at *
  obtain ⟨bound, hard⟩ := hN n (by omega)
  have square : n + 1 ≤ n ^ 2 := lt_self_pow₀ (show 1 < n by omega) one_lt_two
  refine hard (mono solves (bound.trans ((Nat.pow_le_pow_right (by omega) d.le_succ).trans below)) ?_)
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (above.le.trans (Nat.pow_le_pow_left square _)) c

theorem HardInWorstCase.of_sizes (hs : PolyBounded s)
    (h : ∀ c : ℕ, ∀ᶠ n in atTop, ∀ D : Str (s n) → Bool, HasCirc D (n ^ c) → ∃ a : α, codeLength a ≤ s n ∧
      ¬ ((a ∈ A.yes → D (input (s n) a) = true) ∧ (a ∈ A.no → D (input (s n) a) = false))) : HardInWorstCase A := by
  have hard := hard_of_sizes (Solves := fun s S => ∃ D : Str s → Bool, HasCirc D S ∧ ∀ a : α, codeLength a ≤ s →
      (a ∈ A.yes → D (input s a) = true) ∧ (a ∈ A.no → D (input s a) = false))
    (fun {s t _ _} ⟨D, hD, right⟩ le le' => ⟨fun z => D (fit t z), (hD.comp_proj (isProj_resize (m := s) (n := t))).mono le',
      fun a short => by simpa only [fit_input short] using right a (short.trans le)⟩) hs
    fun c => (h c).mono fun n h ⟨D, hD, right⟩ => let ⟨a, short, wrong⟩ := h D hD; wrong (right a short)
  exact fun c => (hard c).mono fun t hard D hD =>
    by_contra fun none => hard ⟨D, hD, fun a short => by_contra fun wrong => none ⟨a, short, wrong⟩⟩

/-- A problem is hard if a small circuit maps two indistinguishable distributions mostly to yes-instances and mostly to
no-instances. -/
theorem HardInWorstCase.of_indistinguishable {X : ℕ → Type} [∀ n, Bits (X n)] {μ ν : ∀ n, Law (X n)} (h : Indistinguishable μ ν)
    (hs : PolyBounded s) (code : ∀ n, X n → Str (s n)) (hcode : PolySize code)
    (yes : ∀ᶠ n in atTop, ((μ n).pr fun x => ¬ ∃ a ∈ A.yes, codeLength a ≤ s n ∧ code n x = input (s n) a) ≤ 1 / 4)
    (no : ∀ᶠ n in atTop, ((ν n).pr fun x => ¬ ∃ a ∈ A.no, codeLength a ≤ s n ∧ code n x = input (s n) a) ≤ 1 / 4) :
    HardInWorstCase A := by
  refine .of_sizes hs fun c => ?_
  filter_upwards [h.map hcode (c + 1), yes, no, eventually_ge_atTop 4] with n hidden yes no large D hD
  by_contra solves
  simp only [not_exists, not_and (a := _ ≤ _), not_not] at solves
  have close := (hidden.mono (Nat.pow_le_pow_right (by omega) c.le_succ)
    (one_div_natCast_le (S := 4) (by decide) (large.trans (Nat.le_self_pow c.succ_ne_zero n)))) _ hD.ofBool
  simp only [Law.pr_map, F2.ofBool_eq_one] at close
  have rejects := le_trans ((μ n).pr_mono (E := fun x => ¬ D (code n x) = true)
    fun x h ⟨a, ha, short, e⟩ => h (by rw [e]; exact (solves a short).1 ha)) yes
  have accepts := le_trans ((ν n).pr_mono (E := fun x => D (code n x) = true)
    fun x h ⟨a, ha, short, e⟩ => by rw [e, (solves a short).2 ha] at h; cases h) no
  rw [Law.pr_not] at rejects
  push_cast at close
  linarith [(abs_le.1 close).2]

/-- **(iii) implies (iv).** -/
theorem HardOnAverage.hardInWorstCase (h : HardOnAverage A) : HardInWorstCase A := by
  obtain ⟨yes, no, s, -, -, hs, hyes, hno, hidden⟩ := h
  have always {S : Set α} {μ : ℕ → Law α} (h : ∀ n, ∀ a ∈ (μ n).support, a ∈ S ∧ codeLength a ≤ s n) (n) :
      (((μ n).map (input (s n))).pr fun x => ¬ ∃ a ∈ S, codeLength a ≤ s n ∧ x = input (s n) a) ≤ 1 / 4 := by
    rw [Law.pr_map, Law.pr_eq_zero_iff.2 fun a mem => not_not.2 ⟨a, (h n a mem).1, (h n a mem).2, rfl⟩]
    norm_num
  exact .of_indistinguishable hidden (polyBounded_of_pbound hs.ptime.pbound) (fun _ x => x) (.of_isProj fun _ => .id)
    (.of_forall (always hyes)) (.of_forall (always hno))

/-- The output of a polynomial-time map is at most polynomially longer than its input. -/
theorem exists_output_bound {f : α → β} (hf : PolyTime f) :
    ∃ s : ℕ → ℕ, PTime enc s ∧ ∀ n a, codeLength a ≤ n → codeLength (f a) ≤ s n :=
  let ⟨c, hc⟩ := hf.ptime.codeLength.pbound
  ⟨fun n => (n + 1) ^ c, by ptime, fun _ a short => (hc a).trans (Nat.pow_le_pow_left (by rw [← codeLength_eq]; omega) c)⟩

/-- A polynomial-time map has small circuits that take padded codes to padded codes. -/
theorem exists_polySize_on_inputs {f : α → β} (hf : PolyTime f) (hs : PTime enc s) :
    ∃ U : ∀ n, Str n → Str (s n), PolySize U ∧ ∀ n a, codeLength a ≤ n → U n (input n a) = input (s n) (f a) := by
  obtain ⟨U, hU, runs⟩ := exists_on_inputs (α := α) (e := enc) (u := fun n : ℕ => n) (m := fun _ => 0)
    (f := fun n a _ => input (s n) (f a)) (by ptime) (by ptime) hs (by ptime [called hf.ptime])
  have hU : Efficient U := efficient_iff.2 hU
  exact ⟨fun n z => U n (z, fun _ => 0), Efficient.polySize (by efficient [hU.call]), fun n a => runs n a _⟩

theorem HardInWorstCase.of_reducesTo (hard : HardInWorstCase A) (h : A.ReducesTo B) : HardInWorstCase B := by
  obtain ⟨f, hf, yes, no⟩ := h
  obtain ⟨s, hs, bound⟩ := exists_output_bound hf
  obtain ⟨U, ⟨t, ht, hU⟩, runs⟩ := exists_polySize_on_inputs hf hs
  refine .of_sizes (polyBounded_of_pbound hs.pbound) fun c => ?_
  obtain ⟨d, total⟩ := polyBounded_iff_eventually.1 ((PolyBounded.id.pow c).add ht)
  filter_upwards [hard d, total] with n hard total D hD
  obtain ⟨a, short, wrong⟩ := hard _ ((hD.comp (hU n)).mono total)
  rw [runs n a short] at wrong
  exact ⟨f a, bound n a short, fun right => wrong ⟨fun h => right.1 (yes a h), fun h => right.2 (no a h)⟩⟩

end LossyFunctions
