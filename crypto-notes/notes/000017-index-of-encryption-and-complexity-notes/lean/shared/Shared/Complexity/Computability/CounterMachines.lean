import Shared.Complexity.Definitions.CounterMachine
import Shared.Complexity.Computability.WhilePrograms

/-! # Building counter machines: from any finite set of states, and from a while program -/

namespace Complexity

open Function

namespace CounterMachine

variable {k : ℕ} {Q Q' : Type}

/-- Renaming the states in an instruction. -/
def Instr.map {C : Type} (φ : Q → Q') : Instr C Q → Instr C Q'
  | .inc i q => .inc i (φ q)
  | .dec i q z => .dec i (φ q) (φ z)

/-- One step of a machine whose states form any type. -/
def next (δ : Q → Instr (Fin k) (Option Q)) : Option Q × (Fin k → ℕ) → Option Q × (Fin k → ℕ)
  | (none, c) => (none, c)
  | (some q, c) => (δ q).exec c

theorem iterate_next_none (δ : Q → Instr (Fin k) (Option Q)) (c : Fin k → ℕ) (t : ℕ) :
    (next δ)^[t] (none, c) = (none, c) := iterate_fixed rfl t

theorem run_eq_iterate (M : CounterMachine k) (n t : ℕ) :
    M.run n t = M.step^[t] (some M.start, fun i => if i.val = 0 then n else 0) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply', ← ih, run]

theorem HaltsWith.unique {M : CounterMachine k} {n : ℕ} {c c' : Fin k → ℕ} (h : M.HaltsWith n c)
    (h' : M.HaltsWith n c') : c = c' := by
  have later {t c} (h : M.run n t = (none, c)) (u : ℕ) : M.run n (t + u) = (none, c) := by
    induction u with
    | zero => exact h
    | succ u ih => exact congrArg M.step ih
  obtain ⟨t, h⟩ := h
  obtain ⟨t', h'⟩ := h'
  exact congrArg Prod.snd ((later h t').symm.trans (Nat.add_comm t' t ▸ later h' t))

/-- The states may form any finite type. -/
theorem exists_of_finite [Finite Q] (δ : Q → Instr (Fin k) (Option Q)) (start : Q) :
    ∃ M : CounterMachine k, ∀ n c, M.HaltsWith n c ↔
      ∃ t, (next δ)^[t] (some start, fun i => if i.val = 0 then n else 0) = (none, c) := by
  obtain ⟨m, ⟨φ⟩⟩ := Finite.exists_equiv_fin Q
  let M : CounterMachine k := ⟨m, φ start, fun q => (δ (φ.symm q)).map (Option.map φ)⟩
  have run (n t) : M.run n t =
      ((next δ)^[t] (some start, fun i => if i.val = 0 then n else 0)).map (Option.map φ) id := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [iterate_succ_apply', CounterMachine.run, ih]
      rcases (next δ)^[t] _ with ⟨_ | q, c⟩
      · rfl
      · show ((δ (φ.symm (φ q))).map (Option.map φ)).exec c = ((δ q).exec c).map (Option.map φ) id
        rw [φ.symm_apply_apply]
        cases δ q <;> simp [Instr.map, Instr.exec, apply_ite (Option.map φ)]
  refine ⟨M, fun n c => exists_congr fun t => ?_⟩
  rw [run]
  rcases (next δ)^[t] _ with ⟨_ | q, c⟩ <;> simp

end CounterMachine

namespace WhileProgram

open CounterMachine

variable {k : ℕ} {Q : Type} {δ : Q → Instr (Fin k) (Option Q)} {p : WhileProgram} {q : Q} {exit : Option Q}

/-- The instructions from the state `q` up to the state `exit` spell out the program. -/
def Spelled (δ : Q → Instr (Fin k) (Option Q)) : WhileProgram → Q → Option Q → Prop
  | inc i, q, exit => ∃ h, δ q = .inc ⟨i, h⟩ exit
  | dec i, q, exit => ∃ h, δ q = .dec ⟨i, h⟩ exit exit
  | seq p p', q, exit => ∃ m, Spelled δ p q (some m) ∧ Spelled δ p' m exit
  | loop i p, q, exit => ∃ h b m, δ q = .dec ⟨i, h⟩ (some b) exit ∧ δ b = .inc ⟨i, h⟩ (some m) ∧ Spelled δ p m (some q)

theorem next_inc {i h} (eq : δ q = .inc ⟨i, h⟩ exit) (s : ℕ → ℕ) :
    next δ (some q, fun j => s j) = (exit, fun j : Fin k => update s i (s i + 1) j) := by
  simp only [next, eq, Instr.exec, Prod.mk.injEq, true_and, funext_iff, Fin.ext_iff, update_apply]
  grind

theorem next_dec {i h z} (eq : δ q = .dec ⟨i, h⟩ exit z) (s : ℕ → ℕ) :
    next δ (some q, fun j => s j) = (if s i = 0 then z else exit, fun j : Fin k => update s i (s i - 1) j) := by
  simp only [next, eq, Instr.exec, Prod.mk.injEq, true_and, funext_iff, Fin.ext_iff, update_apply]
  grind

/-- The test of a loop, which decrements the counter and then restores it. -/
theorem next_test {i h b m} (test : δ q = .dec ⟨i, h⟩ (some b) exit) (undo : δ b = .inc ⟨i, h⟩ (some m)) (s : ℕ → ℕ) :
    (s i = 0 → next δ (some q, fun j => s j) = (exit, fun j : Fin k => s j)) ∧
      (s i ≠ 0 → next δ (next δ (some q, fun j => s j)) = (some m, fun j : Fin k => s j)) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [next_dec test, ite_eq_left z, show s i - 1 = s i by omega, update_eq_self]
  · rw [next_dec test, ite_eq_right z, next_inc undo, update_idem, update_self, show s i - 1 + 1 = s i by omega, update_eq_self]

theorem Runs.reaches {s v : ℕ → ℕ} (h : p.Runs s v) (sp : Spelled δ p q exit) :
    ∃ t, (next δ)^[t] (some q, fun j => s j) = (exit, fun j : Fin k => v j) := by
  induction h generalizing q exit with
  | inc => exact ⟨1, next_inc sp.2 _⟩
  | dec => exact ⟨1, (next_dec sp.2 _).trans (by rw [ite_self])⟩
  | seq _ _ a b =>
    obtain ⟨m, sp, sp'⟩ := sp
    obtain ⟨t, a⟩ := a sp
    obtain ⟨u, b⟩ := b sp'
    exact ⟨u + t, by rw [iterate_add_apply, a, b]⟩
  | done z =>
    obtain ⟨_, _, _, test, undo, _⟩ := sp
    exact ⟨1, (next_test test undo _).1 z⟩
  | again z _ _ a b =>
    obtain ⟨u, b⟩ := b sp
    obtain ⟨_, _, _, test, undo, body⟩ := sp
    obtain ⟨t, a⟩ := a body
    exact ⟨u + t + 1 + 1, by
      rw [iterate_succ_apply, iterate_succ_apply, (next_test test undo _).2 z, iterate_add_apply, a, b]⟩

/-- A machine that halts has run through the program on its way. -/
theorem Spelled.runs (sp : Spelled δ p q exit) {s : ℕ → ℕ} {t : ℕ} {c : Fin k → ℕ}
    (h : (next δ)^[t] (some q, fun j => s j) = (none, c)) :
    ∃ v, p.Runs s v ∧ ∃ u < t, (next δ)^[u] (exit, fun j => v j) = (none, c) := by
  induction p generalizing q exit s t with
  | inc i =>
    obtain _ | t := t
    · cases h
    · exact ⟨_, .inc, t, t.lt_succ_self, by rwa [iterate_succ_apply, next_inc sp.2] at h⟩
  | dec i =>
    obtain _ | t := t
    · cases h
    · exact ⟨_, .dec, t, t.lt_succ_self, by rwa [iterate_succ_apply, next_dec sp.2, ite_self] at h⟩
  | seq p p' a b =>
    obtain ⟨m, sp, sp'⟩ := sp
    obtain ⟨v, hv, u, hu, h⟩ := a sp h
    obtain ⟨w, hw, u', hu', h⟩ := b sp' h
    exact ⟨w, hv.seq hw, u', hu'.trans hu, h⟩
  | loop i p a =>
    obtain ⟨_, _, _, test, undo, body⟩ := sp
    induction t using Nat.strong_induction_on generalizing s with | _ t ih =>
    obtain _ | t := t
    · cases h
    rw [iterate_succ_apply] at h
    by_cases z : s i = 0
    · exact ⟨s, .done z, t, t.lt_succ_self, (next_test test undo s).1 z ▸ h⟩
    have h' : (next δ)^[t + 1] (next δ (some q, fun j => s j)) = (none, c) := by rw [iterate_succ_apply', h]; rfl
    rw [iterate_succ_apply, (next_test test undo s).2 z] at h'
    obtain ⟨v, hv, u, hu, h⟩ := a body h'
    obtain ⟨w, hw, u', hu', h⟩ := ih u (by omega) h
    exact ⟨w, .again z hv hw, u', by omega, h⟩

/-- The places in a program. -/
def Place : WhileProgram → Type
  | inc _ | dec _ => Unit
  | seq p q => p.Place ⊕ q.Place
  | loop _ p => Bool ⊕ p.Place

instance finite_place : ∀ p : WhileProgram, Finite p.Place
  | inc _ | dec _ => inferInstanceAs (Finite Unit)
  | seq p q => have := finite_place p; have := finite_place q; inferInstanceAs (Finite (_ ⊕ _))
  | loop _ p => have := finite_place p; inferInstanceAs (Finite (_ ⊕ _))

/-- The place where a program starts. -/
def entry : ∀ p : WhileProgram, p.Place
  | inc _ | dec _ => ()
  | seq p _ => .inl p.entry
  | loop _ _ => .inl false

/-- The largest counter that a program mentions. -/
def top : WhileProgram → ℕ
  | inc i | dec i => i
  | seq p q => max p.top q.top
  | loop i p => max i p.top

theorem exists_spelled (p : WhileProgram) (lt : p.top < k) (φ : p.Place → Q) (exit : Option Q) :
    ∃ d : p.Place → Instr (Fin k) (Option Q), ∀ δ, (∀ x, δ (φ x) = d x) → Spelled δ p (φ p.entry) exit := by
  induction p generalizing exit with
  | inc i => exact ⟨fun _ => .inc ⟨i, lt⟩ exit, fun δ h => ⟨lt, h _⟩⟩
  | dec i => exact ⟨fun _ => .dec ⟨i, lt⟩ exit exit, fun δ h => ⟨lt, h _⟩⟩
  | seq p q a b =>
    obtain ⟨d, a⟩ := a (max_lt_iff.1 lt).1 (fun x => φ (.inl x)) (some (φ (.inr q.entry)))
    obtain ⟨d', b⟩ := b (max_lt_iff.1 lt).2 (fun x => φ (.inr x)) exit
    exact ⟨Sum.elim d d', fun δ h => ⟨_, a δ fun x => h (.inl x), b δ fun x => h (.inr x)⟩⟩
  | loop i p a =>
    obtain ⟨hi, hp⟩ := max_lt_iff.1 lt
    obtain ⟨d, a⟩ := a hp (fun x => φ (.inr x)) (some (φ (.inl false)))
    exact ⟨Sum.elim (fun b => bif b then .inc ⟨i, hi⟩ (some (φ (.inr p.entry))) else
      .dec ⟨i, hi⟩ (some (φ (.inl true))) exit) d,
      fun δ h => ⟨hi, _, _, h (.inl false), h (.inl true), a δ fun x => h (.inr x)⟩⟩

/-- Every while program is run by a counter machine. -/
theorem exists_counterMachine (p : WhileProgram) : ∃ (k : ℕ) (M : CounterMachine (k + 2)),
    ∀ n c, M.HaltsWith n c ↔ ∃ v, p.Runs (regs [n]) v ∧ c = fun i => v i.val := by
  obtain ⟨δ, sp⟩ := exists_spelled (k := p.top + 2) p (by omega) id none
  replace sp := sp δ fun _ => rfl
  obtain ⟨M, hM⟩ := exists_of_finite δ p.entry
  refine ⟨_, M, fun n c => ?_⟩
  have input : (fun i : Fin (p.top + 2) => if i.val = 0 then n else 0) = fun i => regs [n] i.val :=
    funext fun i => by cases i.val <;> simp
  rw [hM, input]
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨v, hv, u, _, h⟩ := sp.runs h
    exact ⟨v, hv, congrArg Prod.snd (h.symm.trans (iterate_next_none ..))⟩
  · rintro ⟨v, hv, rfl⟩
    exact hv.reaches sp

end WhileProgram

end Complexity
