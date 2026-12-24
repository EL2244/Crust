import Mathlib
import Shared.Cryptography.Basic

/-!
# Computations in steps

The search for a path, the stages of a gate, the gates of a copy and the levels of the scheme all have one form: a state passes
through `d` steps, and each step has its own random data. The three facts needed about such a computation are that errors add up,
that what the steps publish can be replaced from the last step backwards, and that it takes polynomial time.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Function

variable {d : ℕ} {X : ℕ → Type} {T : Fin d → Type}

/-- The state after the first `j` steps. -/
def scan (step : ∀ i : Fin d, X i → X (i + 1)) (start : X 0) : ∀ j, j ≤ d → X j
  | 0, _ => start
  | j + 1, h => step ⟨j, h⟩ (scan step start j (Nat.le_of_succ_le h))

/-- The state does not depend on the data of later steps. -/
theorem scan_update (step : ∀ i : Fin d, T i → X i → X (i + 1)) (start : X 0) (t : ∀ i, T i) (i : Fin d) (a : T i) {j : ℕ}
    (hj : j ≤ d) (le : j ≤ i) :
    scan (fun i' => step i' (update t i a i')) start j hj = scan (fun i' => step i' (t i')) start j hj := by
  induction j with
  | zero => rfl
  | succ j ih => rw [scan, scan, ih _ (by omega), update_of_ne (Fin.ne_of_val_ne (by simp only; omega))]

/-- If each step spoils a good state with probability at most `ε`, then `j` steps do so with probability at most `j ε`. -/
theorem pr_scan_le (μ : ∀ i, Law (T i)) (step : ∀ i : Fin d, T i → X i → X (i + 1)) (start : X 0)
    (Good : ∀ j, j ≤ d → X j → Prop) {ε : ℝ} (first : Good 0 d.zero_le start)
    (next : ∀ (i : Fin d) x, Good i i.2.le x → ((μ i).pr fun t => ¬Good (i + 1) i.2 (step i t x)) ≤ ε) (j : ℕ) (hj : j ≤ d) :
    ((Law.pi μ).pr fun t => ¬Good j hj (scan (fun i => step i (t i)) start j hj)) ≤ j * ε := by
  classical
  induction j with
  | zero => simp [scan, first]
  | succ j ih =>
    have nonneg : 0 ≤ ε := (Law.pr_nonneg _ _).trans (next ⟨0, by omega⟩ start first)
    rw [Law.pr_pi_update μ ⟨j, hj⟩]
    refine (Law.ex_le_add_pr _ (bad := fun t => ¬Good j (by omega) (scan (fun i => step i (t i)) start j (by omega))) nonneg
      (fun _ => Law.pr_le_one _ _) fun t good => ?_).trans (by have := ih (by omega); push_cast; linarith)
    refine (Law.pr_congr _ fun a => ?_).trans_le (next ⟨j, hj⟩ _ (not_not.1 good))
    rw [scan, scan_update step start t ⟨j, hj⟩ a _ le_rfl, update_self]

/-- **The hybrid argument.** Step `i` has a secret `σ i`, and it publishes something that depends on this secret and on the state,
which is a function of the earlier secrets. If, for a random secret, this looks like `ν i` whatever the state, then everything
published looks like independent samples from the laws `ν i`. -/
theorem indist_scan {Y : Fin d → Type} [∀ i, Bits (Y i)] (μ : ∀ i, Law (T i)) (step : ∀ i : Fin d, T i → X i → X (i + 1))
    (start : X 0) (publish : ∀ i : Fin d, X i → T i → Law (Y i)) (ν : ∀ i, Law (Y i)) {S : ℕ} {ε : ℝ}
    (hides : ∀ i x, (μ i).bind (publish i x) ≈[S, ε] ν i) :
    ((Law.pi μ).bind fun σ => Law.pi fun i => publish i (scan (fun i => step i (σ i)) start i i.2.le) (σ i))
      ≈[S, d * ε] Law.pi ν := by
  let hybrid (j : ℕ) (σ : ∀ i, T i) (i : Fin d) : Law (Y i) :=
    if i.val < j then publish i (scan (fun i => step i (σ i)) start i i.2.le) (σ i) else ν i
  suffices one : ∀ j < d, ((Law.pi μ).bind fun σ => Law.pi (hybrid j σ)) ≈[S, ε] (Law.pi μ).bind fun σ => Law.pi (hybrid (j + 1) σ) by
    simpa [hybrid] using (Indist.chain (H := fun j => (Law.pi μ).bind fun σ => Law.pi (hybrid j σ)) one).symm
  intro j hj
  obtain ⟨j, rfl⟩ : ∃ i : Fin d, i.val = j := ⟨⟨j, hj⟩, rfl⟩
  -- The secret of step `j` is used nowhere else in the two hybrids.
  have before (σ) : hybrid j σ = update (hybrid j σ) j (ν j) := by
    rw [show ν j = hybrid j σ j by simp [hybrid], update_eq_self]
  have after (σ a) : hybrid (j + 1) (update σ j a) =
      update (hybrid j σ) j (publish j (scan (fun i => step i (σ i)) start j j.2.le) a) := by
    funext i
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · have ne : i ≠ j := Fin.ne_of_val_ne lt.ne
      simp only [hybrid, update_of_ne ne, ite_eq_left lt, ite_eq_left (Nat.lt_succ_of_lt lt), scan_update step start σ j a i.2.le lt.le]
    · obtain rfl := Fin.ext eq
      simp only [hybrid, update_self, ite_eq_left (Nat.lt_succ_self _), scan_update step start σ i a i.2.le le_rfl]
    · simp only [hybrid, update_of_ne (Fin.ne_of_val_ne gt.ne'), ite_eq_right gt.not_gt, ite_eq_right (show ¬i.val < j + 1 by omega)]
  conv_rhs => rw [← Law.pi_resample_one μ j, Law.bind_bind]
  refine Indist.bind _ fun σ => ?_
  conv_lhs => rw [before]
  simp only [Law.map_bind, after, Law.pi_update]
  rw [Law.bind_comm (μ j)]
  exact Indist.bind _ fun y => ((hides j _).map_proj (f := update y j) (by fun_prop)).symm

theorem ptime_scan {α : Type} {e : α → Tree} {d j : α → ℕ} {X : α → ℕ → Type} [∀ a j, Coded (X a j)]
    {step : ∀ a (i : Fin (d a)), X a i → X a (i + 1)} {start : ∀ a, X a 0} {le : ∀ a, j a ≤ d a}
    (short : Bounded (ext e fun _ => ℕ) fun p => X p.1 p.2)
    (hstep : PTime (ext (ext e fun a => Fin (d a)) fun p => X p.1 p.2) fun p => step p.1.1 p.1.2 p.2)
    (hstart : PTime e start) (hj : PTime e j) : PTime e fun a => scan (step a) (start a) (j a) (le a) := by
  let state (a : α) (i : ℕ) : Option (X a i) := if h : i ≤ d a then some (scan (step a) (start a) i h) else none
  obtain ⟨b, hb, small⟩ := Bounded.uniform (β := fun a i => Option (X a i)) short.option hj.pbound
  refine .of_some ((PTime.trajectory (σ := state) hj (hstart.some.congr fun a => by simp [state, scan]) hb
    (fun a i hi => small a i hi _) ?_).congr fun a => by simp [state, le a])
  have lt (p : Σ a, Fin (j a)) : p.2.val < d p.1 := p.2.2.trans_le (le _)
  let code (p : Σ a, Fin (j a)) : Tree := .node (ext e (fun a => Fin (j a)) p) (enc (state p.1 p.2))
  have current : PTime code fun p => scan (step p.1) (start p.1) p.2 (lt p).le :=
    .of_some (PTime.congr (f := fun p : Σ a, Fin (j a) => state p.1 p.2) PTree.self.snd fun p => by simp [state, (lt p).le])
  exact (hstep.pull (e' := code) (fun p => ⟨⟨p.1, ⟨p.2, lt p⟩⟩, scan (step p.1) (start p.1) p.2 (lt p).le⟩)
    (PTree.node PTree.self.fst current)).some.congr fun p => dite_eq_left (lt p)

/-- The usual case, in which the type of the state does not change. -/
@[ptime] theorem ptime_scan_const {α : Type} {e : α → Tree} {d j : α → ℕ} {X : α → Type} [∀ a, Coded (X a)]
    {step : ∀ a, Fin (d a) → X a → X a} {start : ∀ a, X a} {le : ∀ a, j a ≤ d a} (short : Bounded e X)
    (hstep : PTime (ext (ext e fun a => Fin (d a)) fun p => X p.1) fun p => step p.1.1 p.1.2 p.2)
    (hstart : PTime e start) (hj : PTime e j) : PTime e fun a => scan (X := fun _ => X a) (step a) (start a) (j a) (le a) :=
  ptime_scan (X := fun a _ => X a) (short.pull _ ptree_ext) hstep hstart hj

end Homomorphic
