import SumOfPermutations.Programming.Trees

/-!
# A program takes a constant number of steps for each tick

Each operation in the text of a program runs at most once, plus once for each pass through a loop. So if we charge the
size of the program once at the start and once for each tick, we never charge less than the true number of steps.
-/

noncomputable section
namespace SumOfPermutations
variable {α β : Type}

namespace Metered

/-- The mean payoff of a computation that starts with the cost `c` already spent. -/
def mean (m : Metered α) (φ : α → Cost → ℝ) (c : Cost) : ℝ := (m.run c).ex fun out => φ out.1 out.2

@[simp] theorem mean_pure (a : α) (φ : α → Cost → ℝ) : mean (pure a) φ = φ a := rfl

@[simp] theorem mean_bind (m : Metered α) (f : α → Metered β) (φ : β → Cost → ℝ) :
    mean (m >>= f) φ = mean m fun a => mean (f a) φ := rfl

@[simp] theorem mean_spend (s q : ℕ) (φ : Unit → Cost → ℝ) :
    mean (spend s q) φ = fun c => φ () ⟨c.steps + s, c.queries + q⟩ := rfl

@[simp] theorem mean_lift (μ : Law α) (φ : α → Cost → ℝ) : mean (liftM μ) φ = fun c => μ.ex (φ · c) := rfl

theorem mem_support_pure {a : α} {c : Cost} {out : α × Cost} :
    out ∈ ((pure a : Metered α).run c).support ↔ out = (a, c) := by
  simp

theorem mem_support_bind {m : Metered α} {f : α → Metered β} {c : Cost} {out : β × Cost} :
    out ∈ ((m >>= f).run c).support ↔ ∃ mid ∈ (m.run c).support, out ∈ ((f mid.1).run mid.2).support :=
  Law.mem_support_bind

end Metered

namespace Proc
variable {X Y : Type} (F : X → Y) (C : ℕ)

/-- Run a procedure, and charge `C` steps for each tick. -/
def tally : Proc X Y α → Metered α
  | ret a => pure a
  | tick next => do spend C 0; next.tally
  | ask x next => do spend 0 1; (next (F x)).tally
  | draw μ next => do (next (← μ)).tally

theorem mean_tally (p : Proc X Y α) (φ : α → Cost → ℝ) : (p.tally F C).mean φ =
    p.mean (fun x k c => k (F x) ⟨c.steps, c.queries + 1⟩) (fun k c => k ⟨c.steps + C, c.queries⟩) φ := by
  induction p <;> simp [tally, mean, *]

theorem mean_tally_bind (p : Proc X Y α) (f : α → Proc X Y β) (φ : β → Cost → ℝ) :
    ((p >>= f).tally F C).mean φ = (p.tally F C).mean fun a => ((f a).tally F C).mean φ := by
  simp only [mean_tally, mean_bind]

theorem Mirrors.mean_tally {w : α → β} {p' : Proc X Y β} {p : Proc X Y α} (h : Mirrors id id w p' p) (φ : β → Cost → ℝ) :
    (p'.tally F C).mean φ = (p.tally F C).mean fun a => φ (w a) := by
  rw [Proc.mean_tally, Proc.mean_tally]
  exact h _ _ _ _ (fun _ _ => rfl) φ

theorem mean_tally_result (p : Proc X Y α) (φ : α → ℝ) (c : Cost) : (p.tally F C).mean (fun a _ => φ a) c = (p.run F).ex φ := by
  induction p generalizing c <;> simp [tally, run, *]

theorem mean_tally_steps (p : Proc X Y α) (c : Cost) :
    (p.tally F C).mean (fun _ c' => c'.steps) c = c.steps + C * p.meanTicks F := by
  induction p generalizing c <;> simp [tally, meanTicks, Law.ex_add, Law.ex_const_mul, mul_add, add_assoc, *]

theorem Within.mean_tally_le {p : Proc X Y α} {x y r : ℝ} {reserve : α → ℝ} (h : p.Within (x * C) y reserve r) {c : Cost}
    {φ : α → Cost → ℝ}
    (le : ∀ a c', x * c'.steps + y * c'.queries + reserve a ≤ x * c.steps + y * c.queries + r → φ a c' ≤ 0) :
    (p.tally F C).mean φ c ≤ 0 := by
  induction p generalizing r c with
  | ret a => exact le a c (add_le_add le_rfl h)
  | tick next ih => exact ih h (c := ⟨c.steps + C, c.queries⟩) fun a c' h => le a c' (by push_cast at h; linarith)
  | ask q next ih => exact ih _ (h _) (c := ⟨c.steps, c.queries + 1⟩) fun a c' h => le a c' (by push_cast at h; linarith)
  | draw μ next ih => exact μ.ex_le_const fun b => ih b (h b) le

end Proc

namespace Program
variable {X Y s t : Shape}

/-- The number of operations, queries and loops in the text of a program. -/
def size : {s t : Shape} → Program X Y s t → ℕ
  | _, _, .operation _ | _, _, .query => 1
  | _, _, .andThen p p' | _, _, .both p p' => p.size + p'.size
  | _, _, @switch _ _ _ _ α _ test branch => letI := Fintype.ofFinite α; test.size + ∑ c, (branch c).size
  | _, _, .loop test body => 1 + test.size + body.size

/-- The payoff `φ` is at most the payoff `ψ` whenever the second cost is ahead by `lead` steps or more. -/
private def Below (lead : ℕ) (φ ψ : Cost → ℝ) : Prop := ∀ s s' q, s + lead ≤ s' → φ ⟨s, q⟩ ≤ ψ ⟨s', q⟩

private theorem Below.mono {k k' : ℕ} {φ ψ : Cost → ℝ} (h : Below k φ ψ) (le : k ≤ k') : Below k' φ ψ :=
  fun s s' q ahead => h s s' q (by omega)

variable {G K : Type} [AddGroup G] [Fintype G] (F : X.Value G K → Y.Value G K) {C : ℕ}

private theorem run_below (p : Program X Y s t) (hC : p.size ≤ C) (a : s.Value G K) {k : ℕ} {φ ψ : t.Value G K → Cost → ℝ}
    (h : ∀ b, Below k (φ b) (ψ b)) : Below (p.size + k) ((p.run G K F a).mean φ) (((p.toProc G K a).tally F C).mean ψ) := by
  induction p generalizing k with
  | operation o => exact fun s s' q ahead => (o.run G K a).ex_mono fun b => h b (s + 1) s' q (by rw [size] at ahead; omega)
  | query => exact fun s s' q ahead => h (F a) (s + 1) s' (q + 1) (by rw [size] at ahead; omega)
  | andThen p p' first second =>
    simp only [size, run, toProc, Metered.mean_bind, Proc.mean_tally_bind] at hC ⊢
    exact (first (by omega) a fun b => second (by omega) b h).mono (by omega)
  | both p p' first second =>
    simp only [size, run, toProc, Metered.mean_bind, Proc.mean_tally_bind] at hC ⊢
    exact (first (by omega) a fun b => second (by omega) a fun b' => h (b, b')).mono (by omega)
  | @switch _ _ α _ test branch first second =>
    let _ := Fintype.ofFinite α
    simp only [size, run, toProc, Metered.mean_bind, Proc.mean_tally_bind, add_assoc] at hC ⊢
    refine first (by omega) a fun c => ?_
    have part := Finset.single_le_sum (f := fun c => (branch c).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    exact (second c (part.trans (le_of_add_le_right hC)) a h).mono (Nat.add_le_add_right part k)
  | loop test body first second =>
    rw [size] at hC ⊢
    suffices ∀ n b, Below (test.size + k) (Metered.mean (countDown (test.run G K F) (body.run G K F) n b) φ)
        (((countDown (test.toProc G K) (fun b => .tick (body.toProc G K b)) n b).tally F C).mean ψ) from
      fun s s' q ahead => this a.1 a.2 (s + 1) s' q (by omega)
    intro n
    induction n with
    | zero => exact fun b => (h (0, b)).mono (by omega)
    | succ n ih =>
      simp only [countDown, Metered.mean_bind, Proc.mean_tally_bind]
      refine fun b => first (by omega) b (Bool.rec (h (n + 1, b)) fun s s' q ahead => ?_)
      simp only [ite_true, Metered.mean_bind, Proc.mean_tally_bind]
      exact second (by omega) b ih s (s' + C) q (by omega)

variable (p : Program X Y s t) (a : s.Value G K)

/-- The tally has the same result and the same number of queries as the true run, and at least as many steps. -/
theorem mean_run_le (hC : p.size ≤ C) {φ : t.Value G K → Cost → ℝ} (mono : ∀ b s s' q, s ≤ s' → φ b ⟨s, q⟩ ≤ φ b ⟨s', q⟩)
    (c : Cost) : (p.run G K F a).mean φ c ≤ ((p.toProc G K a).tally F C).mean φ ⟨c.steps + C, c.queries⟩ :=
  run_below F p hC a (k := 0) mono c.steps _ c.queries (by omega)

theorem mean_run_queries (φ : t.Value G K → ℕ → ℝ) (c : Cost) : (p.run G K F a).mean (fun b c => φ b c.queries) c =
    ((p.toProc G K a).tally F p.size).mean (fun b c => φ b c.queries) ⟨c.steps + p.size, c.queries⟩ := by
  refine le_antisymm (p.mean_run_le F a le_rfl (by simp) c) ?_
  simpa only [Metered.mean, Law.ex_neg, neg_le_neg_iff] using
    p.mean_run_le F a le_rfl (φ := fun b c => -φ b c.queries) (by simp) c

theorem mean_run_result (φ : t.Value G K → ℝ) (c : Cost) :
    (p.run G K F a).mean (fun b _ => φ b) c = ((p.toProc G K a).run F).ex φ :=
  (p.mean_run_queries F a (fun b _ => φ b) c).trans (Proc.mean_tally_result ..)

theorem mean_run_steps_le (hC : p.size ≤ C) (c : Cost) :
    (p.run G K F a).mean (fun _ c' => c'.steps) c ≤ c.steps + C * (1 + (p.toProc G K a).meanTicks F) := by
  refine (p.mean_run_le F a hC (by simp) c).trans_eq ?_
  rw [Proc.mean_tally_steps]
  push_cast
  ring

variable {p a} in
/-- A program stays within the budget of the procedure that it mirrors, plus the price of one tick. -/
theorem run_within (hC : p.size ≤ C) {w : α → t.Value G K} {proc : Proc _ _ α} (h : Proc.Mirrors id id w (p.toProc G K a) proc)
    {x y r : ℝ} {reserve : α → ℝ} (hx : 0 ≤ x) (within : proc.Within (x * C) y reserve r) (c : Cost) :
    ∀ out ∈ ((p.run G K F a).run c).support, ∃ v, w v = out.1 ∧
      x * out.2.steps + y * out.2.queries + reserve v ≤ x * (c.steps + C : ℕ) + y * c.queries + r := by
  classical
  let fine (b : t.Value G K) (c' : Cost) : Prop :=
    ∃ v, w v = b ∧ x * c'.steps + y * c'.queries + reserve v ≤ x * (c.steps + C : ℕ) + y * c.queries + r
  suffices (((p.run G K F a).run c).pr fun out => ¬fine out.1 out.2) ≤ 0 from fun out mem =>
    not_not.1 (Law.pr_eq_zero_iff.1 (this.antisymm (Law.pr_nonneg _ _)) out mem)
  rw [Law.pr_eq]
  refine (p.mean_run_le F a hC (φ := fun b c' => if ¬fine b c' then 1 else 0) (fun b s s' q le => ?_) c).trans ?_
  · have less : fine b ⟨s', q⟩ → fine b ⟨s, q⟩ := Exists.imp fun v h =>
      ⟨h.1, by linarith [h.2, mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 le) hx]⟩
    by_cases h : fine b ⟨s', q⟩
    · rw [ite_eq_right (not_not.2 h), ite_eq_right (not_not.2 (less h))]
    · rw [ite_eq_left h]; split_ifs <;> norm_num
  · rw [h.mean_tally]
    exact within.mean_tally_le F C fun v c' le => (ite_eq_right (not_not.2 ⟨v, rfl, le⟩)).le

end Program
end SumOfPermutations
