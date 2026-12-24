import MonotoneMatching.LogSpace.Attribute
import MonotoneMatching.LogSpace.Functions

/-!
# Rules for logarithmic space

Arithmetic, logic, bounded quantifiers, counting and bounded iteration stay within logarithmic space. The tactic `logspace`
applies these rules, and any later ones with the attribute of that name, following the shape of the function.
-/

namespace MonotoneMatching

open Finset

open Classical in
/-- The predicate is decided in logarithmic space. -/
structure LogPred (k : ℕ) (p : Env → Prop) : Prop where
  indicator : LogFun k fun e => if p e then 1 else 0

/-- A function with two further arguments, for which any computed values may be substituted. -/
abbrev LogFun₂ (k : ℕ) (f : Env → ℕ → ℕ → ℕ) : Prop :=
  ∀ k' a b, k ≤ k' → LogFun k' a → LogFun k' b → LogFun k' fun e => f e (a e) (b e)

/-- A predicate with a further argument. -/
abbrev LogPred₁ (k : ℕ) (p : Env → ℕ → Prop) : Prop := ∀ k' a, k ≤ k' → LogFun k' a → LogPred k' fun e => p e (a e)

/-- A predicate with two further arguments. -/
abbrev LogPred₂ (k : ℕ) (p : Env → ℕ → ℕ → Prop) : Prop :=
  ∀ k' a b, k ≤ k' → LogFun k' a → LogFun k' b → LogPred k' fun e => p e (a e) (b e)

variable {k : ℕ} {f g n b start : Env → ℕ} {p q : Env → Prop}

theorem LogPred.mono {k' : ℕ} (h : LogPred k p) (le : k ≤ k') : LogPred k' p := ⟨h.indicator.mono le⟩

/-- Proves `LogFun` and `LogPred` from the rules and the hypotheses, and leaves the goals for which it has no rule. -/
macro "logspace" : tactic => `(tactic| repeat' first
  | with_reducible intro _
  | (with_reducible refine LogFun.mono ‹_› ?_); omega
  | (with_reducible refine LogPred.mono ‹_› ?_); omega
  | (with_reducible show (_ : ℕ) ≤ _); omega
  | apply_logspace_rule)

attribute [logspace] LogFun.length

theorem LogFun.congr (h : LogFun k f) (eq : ∀ e, g e = f e) : LogFun k g := funext eq ▸ h

theorem LogPred.congr (h : LogPred k p) (eq : ∀ e, q e ↔ p e) : LogPred k q := funext (fun e => propext (eq e)) ▸ h

/-! ## Loops -/

theorem LogFun.loop_of_polyBounded {step : Env → ℕ → ℕ → ℕ} (hstart : LogFun k start) (hstep : LogFun₂ k step) (hn : LogFun k n)
    (hb : Env.PolyBounded k b) (small : ∀ e, ∀ i ≤ n e, loop (start e) (step e) i ≤ b e) :
    LogFun k fun e => loop (start e) (step e) (n e) := by
  have const (c : ℕ) : LogFun k fun _ => c := c.rec .zero fun _ ih => ih.succ
  have same (e : Env) : (fun i v => step (e.bind k i v) ((e.bind k i v).var k) ((e.bind k i v).var (k + 1))) = step e := by
    funext i v
    rw [show (e.bind k i v).var k = i by simp [Env.bind], show (e.bind k i v).var (k + 1) = v by simp [Env.bind]]
    exact (hstep k _ _ le_rfl (const i) (const v)).eq_of_agree rfl fun j _ => (ite_eq_right (by omega)).trans (ite_eq_right (by omega))
  have body := hstep (k + 2) _ _ (by omega) ((LogFun.var k).mono (by omega)) (.var (k + 1))
  exact (hstart.bounded_loop body hn hb fun e => by rw [same]; exact small e).congr fun e => by rw [same]

/-- A sequence `σ e 0, σ e 1, …` that obeys a recurrence and stays polynomially bounded. -/
theorem LogFun.recurrence (σ : Env → ℕ → ℕ) (step : Env → ℕ → ℕ → ℕ) (hstart : LogFun k fun e => σ e 0) (hstep : LogFun₂ k step)
    (hn : LogFun k n) (hb : Env.PolyBounded k b) (next : ∀ e, ∀ i < n e, σ e (i + 1) = step e i (σ e i))
    (small : ∀ e, ∀ i ≤ n e, σ e i ≤ b e) : LogFun k fun e => σ e (n e) := by
  have eq (e i) (hi : i ≤ n e) : σ e i = loop (σ e 0) (step e) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [loop, ← ih (by omega), next e i hi]
  exact (hstart.loop_of_polyBounded hstep hn hb fun e i hi => eq e i hi ▸ small e i hi).congr fun e => eq e _ le_rfl

/-! ## Arithmetic -/

@[logspace] theorem LogFun.const (c : ℕ) : LogFun k fun _ => c := c.rec .zero fun _ ih => ih.succ

@[logspace] theorem LogFun.add (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e + g e :=
  .recurrence (fun e i => f e + i) (fun _ _ v => v + 1) hf (fun _ _ _ _ _ hv => hv.succ) hg (hf.polyBounded.add hg.polyBounded)
    (fun _ _ _ => rfl) fun _ _ _ => by omega

@[logspace] theorem LogFun.mul (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e * g e :=
  .recurrence (fun e i => f e * i) (fun e _ v => v + f e) .zero (by logspace) hg (hf.polyBounded.mul hg.polyBounded)
    (fun _ _ _ => rfl) fun _ _ hi => Nat.mul_le_mul_left _ hi

@[logspace] theorem LogFun.sub (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e - g e :=
  have pred {k v} (hv : LogFun k v) : LogFun k fun e => v e - 1 :=
    .recurrence (fun _ i => i - 1) (fun _ i _ => i) .zero (by logspace) hv hv.polyBounded (fun _ _ _ => rfl) fun _ _ _ => by omega
  .recurrence (fun e i => f e - i) (fun _ _ v => v - 1) hf (fun _ _ _ _ _ hv => pred hv) hg hf.polyBounded
    (fun _ _ _ => rfl) fun _ _ _ => Nat.sub_le _ _

@[logspace] theorem LogFun.pow_const (hf : LogFun k f) (c : ℕ) : LogFun k fun e => f e ^ c :=
  c.rec (.const 1) fun _ ih => ih.mul hf

@[logspace] theorem LogFun.min (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => min (f e) (g e) :=
  (hf.sub (hf.sub hg)).congr fun _ => by omega

/-! ## Logic -/

theorem LogPred.eq_zero (hf : LogFun k f) : LogPred k fun e => f e = 0 :=
  ⟨((LogFun.const 1).sub hf).congr fun _ => by split <;> omega⟩

@[logspace] theorem LogPred.const (p : Prop) : LogPred k fun _ => p := ⟨.const _⟩

@[logspace] theorem LogPred.bit (hf : LogFun k f) : LogPred k fun e => e.input[f e]? = some true :=
  ⟨hf.bit.congr fun _ => by split <;> rfl⟩

@[logspace] theorem LogPred.not (hp : LogPred k p) : LogPred k fun e => ¬p e := (eq_zero hp.indicator).congr fun _ => by simp

@[logspace] theorem LogPred.and (hp : LogPred k p) (hq : LogPred k q) : LogPred k fun e => p e ∧ q e :=
  (eq_zero (hp.indicator.mul hq.indicator)).not.congr fun _ => by simp [and_comm]

@[logspace] theorem LogPred.or (hp : LogPred k p) (hq : LogPred k q) : LogPred k fun e => p e ∨ q e :=
  (hp.not.and hq.not).not.congr fun _ => by tauto

@[logspace] theorem LogPred.le (hf : LogFun k f) (hg : LogFun k g) : LogPred k fun e => f e ≤ g e :=
  (eq_zero (hf.sub hg)).congr fun _ => by omega

@[logspace] theorem LogPred.lt (hf : LogFun k f) (hg : LogFun k g) : LogPred k fun e => f e < g e := le hf.succ hg

@[logspace] theorem LogPred.eq (hf : LogFun k f) (hg : LogFun k g) : LogPred k fun e => f e = g e :=
  ((le hf hg).and (le hg hf)).congr fun _ => by omega

@[logspace] theorem LogFun.ite {_ : ∀ e, Decidable (p e)} (hp : LogPred k p) (hf : LogFun k f) (hg : LogFun k g) :
    LogFun k fun e => if p e then f e else g e :=
  ((hp.indicator.mul hf).add (hp.not.indicator.mul hg)).congr fun e => by by_cases h : p e <;> simp [h]

/-- A disjunction of a fixed number of cases. -/
@[logspace] theorem LogPred.exists_finite {ι : Type} [Finite ι] {p : Env → ι → Prop} (hp : ∀ i, LogPred k fun e => p e i) :
    LogPred k fun e => ∃ i, p e i := by
  have some (l : List ι) : LogPred k fun e => ∃ i ∈ l, p e i := by
    induction l with
    | nil => exact (const False).congr (by simp)
    | cons i l ih => exact ((hp i).or ih).congr (by simp)
  have := Fintype.ofFinite ι
  exact (some univ.toList).congr (by simp)

/-! ## Counting -/

@[logspace] theorem LogFun.count {p : Env → ℕ → Prop} {_ : ∀ e, DecidablePred (p e)} (hn : LogFun k n) (hp : LogPred₁ k p) :
    LogFun k fun e => Nat.count (p e) (n e) :=
  .recurrence (fun e => Nat.count (p e)) (fun e i v => v + if p e i then 1 else 0) .zero (by logspace) hn hn.polyBounded
    (fun _ _ _ => Nat.count_succ _ _) fun _ _ hi => (Nat.count_le _).trans hi

@[logspace] theorem LogPred.exists_lt {p : Env → ℕ → Prop} (hn : LogFun k n) (hp : LogPred₁ k p) :
    LogPred k fun e => ∃ i < n e, p e i := by
  classical
  exact congr (p := fun e => ¬Nat.count (p e) (n e) = 0) (by logspace) fun _ => Nat.count_ne_iff_exists.symm

/-- A number is found by counting the numbers below it. -/
theorem LogFun.of_lt_iff (p : Env → ℕ → Prop) (hp : LogPred₁ k p) (hb : LogFun k b) (le : ∀ e, f e ≤ b e)
    (lt_iff : ∀ e i, i < f e ↔ p e i) : LogFun k f := by
  classical
  refine congr (f := fun e => Nat.count (p e) (b e)) (by logspace) fun e => ?_
  obtain ⟨rest, eq⟩ := Nat.exists_eq_add_of_le (le e)
  rw [eq, Nat.count_add, Nat.count_of_forall fun i => (lt_iff e i).1, Nat.count_of_forall_not (by simp [← lt_iff]), add_zero]

@[logspace] theorem LogFun.div (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e / g e := by
  refine of_lt_iff (fun e i => 0 < g e ∧ (i + 1) * g e ≤ f e) (by logspace) hf (fun _ => Nat.div_le_self _ _) fun e i => ?_
  obtain zero | pos := Nat.eq_zero_or_pos (g e)
  · simp [zero]
  · rw [← Nat.le_div_iff_mul_le pos]
    omega

@[logspace] theorem LogFun.mod (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e % g e :=
  (hf.sub (hg.mul (hf.div hg))).congr fun _ => Nat.mod_def _ _

@[logspace] theorem LogFun.sqrt (hf : LogFun k f) : LogFun k fun e => (f e).sqrt :=
  of_lt_iff (fun e i => (i + 1) * (i + 1) ≤ f e) (by logspace) hf (fun _ => Nat.sqrt_le_self _) fun _ _ => Nat.le_sqrt

/-! ## Powers and logarithms -/

theorem LogFun.div_pow (hf : LogFun k f) (c : ℕ) (hg : LogFun k g) : LogFun k fun e => f e / c ^ g e :=
  .recurrence (fun e i => f e / c ^ i) (fun _ _ v => v / c) (hf.congr (by simp)) (by logspace) hg hf.polyBounded
    (fun _ _ _ => by rw [Nat.div_div_eq_div_mul, pow_succ]) fun _ _ _ => Nat.div_le_self _ _

@[logspace] theorem LogFun.log2 (hf : LogFun k f) : LogFun k fun e => (f e).log2 := by
  refine of_lt_iff (fun e i => 0 < f e / 2 ^ (i + 1)) (fun _ _ le hi => .lt .zero ((hf.mono le).div_pow 2 hi.succ)) hf
    (fun _ => Nat.log2_le_self _) fun e i => ?_
  obtain zero | nonzero := eq_or_ne (f e) 0
  · simp [zero]
  · simpa using Nat.le_log2 (k := i + 1) nonzero

/-- A power that is polynomially bounded. -/
theorem LogFun.pow_of_le {c : ℕ} (pos : 0 < c) (hf : LogFun k f) (hb : LogFun k b) (le : ∀ e, c ^ f e ≤ b e) :
    LogFun k fun e => c ^ f e :=
  .recurrence (fun _ i => c ^ i) (fun _ _ v => v * c) (.const _) (by logspace) hf hb.polyBounded (fun _ _ _ => rfl)
    fun e _ hi => (Nat.pow_le_pow_right pos hi).trans (le e)

/-- If `2 ^ g` is polynomially bounded, then so is `c ^ O(g)`. -/
theorem LogFun.pow_of_le_mul {c : ℕ} (pos : 0 < c) (C : ℕ) (hf : LogFun k f) (hg : LogFun k fun e => 2 ^ g e)
    (le : ∀ e, f e ≤ C * g e) : LogFun k fun e => c ^ f e :=
  hf.pow_of_le pos (hg.pow_const (c * C)) fun e =>
    calc c ^ f e ≤ c ^ (C * g e) := Nat.pow_le_pow_right pos (le e)
      _ ≤ (2 ^ c) ^ (C * g e) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = (2 ^ g e) ^ (c * C) := by rw [← pow_mul, ← pow_mul, ← mul_assoc, mul_comm]

end MonotoneMatching
