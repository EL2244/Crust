import Shared.Complexity.WordRAM.Fast.Rules
import Shared.Complexity.WordRAM.Fast.Heap
import Shared.Complexity.Definitions.WordMachine

/-! # From `Fast` and `Samples` to machines -/

noncomputable section

namespace Complexity.WordRAM

theorem scale_le_iff {x : List ℕ} {B : ℕ} : scale x ≤ B ↔ x.length ≤ B ∧ ∀ n ∈ x, n ≤ B := by
  unfold scale
  generalize x.length = k
  induction x with
  | nil => simp
  | cons n x ih => simp only [List.foldr_cons, max_le_iff, ih, List.forall_mem_cons]; tauto

theorem length_le_scale (x : List ℕ) : x.length ≤ scale x := (scale_le_iff.1 le_rfl).1
theorem le_scale {x : List ℕ} {n : ℕ} (mem : n ∈ x) : n ≤ scale x := (scale_le_iff.1 le_rfl).2 n mem

theorem Machine.wordLength_pos (M : Machine) (x : List ℕ) : 0 < M.wordLength x := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem Machine.pow_le_two_pow (M : Machine) (x : List ℕ) {c : ℕ} (le : 2 * c ≤ M.factor) : (scale x + 2) ^ c ≤ 2 ^ M.wordLength x := by
  have lt : scale x < 2 ^ ((scale x).log2 + 1) := Nat.lt_log2_self
  have two : 2 ≤ 2 ^ ((scale x).log2 + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  rw [Machine.wordLength, pow_mul']
  generalize 2 ^ ((scale x).log2 + 1) = P at lt two
  exact (Nat.pow_le_pow_left (show _ ≤ P ^ 2 by nlinarith) c).trans
    ((pow_mul P 2 c).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem rep_nats {l : List ℕ} {v : Val} : Rep l v ↔ v = .ofNats l := by
  induction l generalizing v with
  | nil => exact .rfl
  | cons n l ih =>
    exact ⟨fun ⟨_, _, eq, h, h'⟩ => by rw [eq, rep_scalar.1 h, ih.1 h']; rfl, fun h => ⟨_, _, h, rfl, ih.2 rfl⟩⟩

variable {α : Type} {input : α → List ℕ} {T : α → ℕ}

/-- **From `Samples` to a machine.** The argument `a` is stored as the list `input a`. The time `T` has to cover reading and
writing, and to be polynomial, since the words are short. -/
theorem Samples.exists_machine {μ : α → Law (List ℕ)} (h : letI := Stored.comap input; Samples T μ)
    (reads : ∀ a, (input a).length ≤ T a) (writes : ∀ a, ∀ y ∈ (μ a).support, y.length ≤ T a)
    (poly : ∃ k, ∀ a, T a ≤ (scale (input a) + 2) ^ k) :
    ∃ (M : Machine) (c : ℕ), ∀ a t, (T a + 1) * ((scale (input a) + 2).log2 + 1) ^ c ≤ t →
      M.OutputsLaw (input a) (μ a) t ∧ ∀ r, ∃ y ∈ (μ a).support, M.program.Outputs (M.wordLength (input a)) (input a) r y t := by
  let _ := Stored.comap input
  obtain ⟨k, poly⟩ := poly
  unfold Samples at h
  obtain ⟨u, h⟩ := h
  obtain ⟨c, h⟩ := h (k + 1)
  obtain ⟨p, K, compiled⟩ := u.exists_program
  let d := k + 1 + 1 + (c + 5)
  let M : Machine := ⟨p, 2 * (d * K)⟩
  refine ⟨M, c + 5 + (K + 1), fun a t (late : budget (T a) (scale (input a) + 2) _ ≤ t) => ?_⟩
  have words := M.pow_le_two_pow (input a) le_rfl
  have entries (j) (n) (mem : n ∈ input a) : n ≤ (scale (input a) + 2) ^ (j + 1) :=
    (le_scale mem).trans ((Nat.le_add_right ..).trans (Nat.le_self_pow j.add_one_ne_zero _))
  have ad : Admits T (scale (input a) + 2) (k + 1) a :=
    ⟨by omega, entries k, (poly a).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  generalize scale (input a) + 2 = B at late words entries ad
  obtain ⟨-, D, law, run⟩ := h a B ad
  replace run (r) : u.Eval (B ^ d) (.ofNats (input a)) r (.ofNats (D.run r).1) (D.run r).2 (budget (T a) B c) := by
    obtain ⟨y, rep, ev⟩ := run (.ofNats (input a)) r (rep_nats.2 rfl)
    exact rep_nats.1 rep ▸ ev.mono (ad.pow_le (by omega))
  have mem (r) : (D.run r).1 ∈ (μ a).support := law ▸ D.run_mem r
  have outputs (r) : p.Outputs (M.wordLength (input a)) (input a) r (D.run (r.map (· % 2 ^ M.wordLength (input a)))).1 t := by
    have := reads a
    have := writes a _ (mem (r.map (· % 2 ^ M.wordLength (input a))))
    have : T a + 1 ≤ budget (T a) B c := Nat.le_mul_of_pos_right _ (by positivity)
    have := mul_budget_le ad.two 5 (T a) c
    have : budget (T a) B (c + 5) ≤ B ^ d := budget_le_pow ad.two ad.time (c + 5)
    exact (compiled (ad.two.trans (Nat.le_self_pow (by omega) B)) ((pow_mul ..).ge.trans words) (entries _) (by omega) (run _)).mono
      ((Nat.mul_le_mul (Nat.le_succ K) (by omega)).trans ((mul_budget_le ad.two (K + 1) (T a) (c + 5)).trans late))
  refine ⟨⟨fun r => ⟨_, outputs r⟩, ?_⟩, fun r => ⟨_, mem _, outputs r⟩⟩
  rw [← law, ← D.law_run (n := t) (M.wordLength_pos (input a)) fun r =>
    (run r).length_le.trans (Nat.add_le_add_left ((budget_mono B le_rfl (by omega)).trans late) _)]
  refine congrArg _root_.law (funext fun r => (outputs _).2.trans ?_)
  simp [Function.comp_def, Nat.mod_eq_of_lt]

/-- **From `Fast` to a machine.** -/
theorem Fast.exists_machine {f : α → List ℕ} (h : letI := Stored.comap input; Fast T f)
    (reads : ∀ a, (input a).length ≤ T a) (writes : ∀ a, (f a).length ≤ T a) (poly : ∃ k, ∀ a, T a ≤ (scale (input a) + 2) ^ k) :
    ∃ (M : Machine) (c : ℕ), ∀ a, M.Outputs (input a) (f a) ((T a + 1) * ((scale (input a) + 2).log2 + 1) ^ c) := by
  obtain ⟨M, c, h⟩ := Samples.exists_machine h reads (by simpa [Law.support_pure] using writes) poly
  exact ⟨M, c, fun a => by simpa [Law.support_pure, Machine.Outputs] using (h a _ le_rfl).2 []⟩

/-- A command of the structured language as a machine, if its numbers are polynomial. -/
theorem Cmd.exists_machine {N : Type} [DecidableEq N] (c : Cmd N) {ν : N → ℕ} (inj : Function.Injective ν) (k : ℕ) :
    ∃ (M : Machine) (K : ℕ), ∀ x y t, c.Ends ((scale x + 2) ^ k) (.init x []) (fun s => s.output = y ∧ s.time ≤ t) →
      M.Outputs x y (K * (t + 1)) := by
  obtain ⟨p, K, h⟩ := c.exists_program inj
  let M : Machine := ⟨p, 2 * ((k + 1) * K)⟩
  refine ⟨M, K, fun x y t ends => ?_⟩
  have le : scale x + 2 ≤ (scale x + 2) ^ (k + 1) := Nat.le_self_pow k.add_one_ne_zero _
  have input := scale_le_iff.1 ((Nat.le_add_right ..).trans le)
  obtain ⟨_, out, rfl⟩ := h (r := []) (Q := (· = y)) ((Nat.le_add_left ..).trans le)
    ((pow_mul ..).ge.trans (M.pow_le_two_pow x le_rfl)) input.1 input.2 (ends.of_le (Nat.pow_le_pow_right (by omega) (by omega)))
  exact out

end Complexity.WordRAM
