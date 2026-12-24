import Vrf.Vole.Proof.Val
import Common.Tools.Law
/-! # Runs on tables drawn whole, cut by the list of calls -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk
open scoped ENNReal
variable {Z Ω α β : Type} {V : Z → Type}

/-- The host that reads tables and lists the calls. -/
def reads (g : (z : Z) → V z) (z : Z) (D : Log V) : PMF (V z × Log V) := .pure (g z, ⟨z, g z⟩ :: D)
abbrev run (g : (z : Z) → V z) (p : Prog Z V α) (D : Log V) : PMF (α × Log V) := lawWith (reads g) p D
def Agrees (g : (z : Z) → V z) (D : Log V) : Prop := ∀ e ∈ D, g e.1 = e.2
/-- The calls of a program that draws nothing, the newest first. -/
def trace (g : (z : Z) → V z) : Prog Z V α → Log V
  | .ret _ => []
  | .draw p k => trace g (k p.support_nonempty.some)
  | .ask z k => trace g (k (g z)) ++ [⟨z, g z⟩]

section Tables
variable (g : (z : Z) → V z)
@[simp] theorem agrees_nil : Agrees g [] := fun _ h => nomatch h
theorem agrees_cons {z v} {D : Log V} : Agrees g (⟨z, v⟩ :: D) ↔ g z = v ∧ Agrees g D := by simp [Agrees]
theorem agrees_append {D D' : Log V} : Agrees g (D ++ D') ↔ Agrees g D ∧ Agrees g D' := by
  simp [Agrees, or_imp, forall_and]
@[simp] theorem trace_pure (a : α) : trace g (pure a) = [] := rfl
@[simp] theorem trace_call (z : Z) : trace g (call z) = [⟨z, g z⟩] := rfl
@[simp] theorem trace_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    trace g (p >>= f) = trace g (f (val g p)) ++ trace g p := by
  induction p with
  | ret a => exact (List.append_nil _).symm
  | draw p k ih => exact ih _
  | ask z k ih => exact (congrArg (· ++ _) (ih _)).trans (List.append_assoc ..)
@[simp] theorem trace_map (f : α → β) (p : Prog Z V α) : trace g (f <$> p) = trace g p := trace_bind g p _
theorem agrees_trace (p : Prog Z V α) : Agrees g (trace g p) := by
  induction p with
  | ret a => exact agrees_nil g
  | draw p k ih => exact ih _
  | ask z k ih => exact (agrees_append g).2 ⟨ih _, by simp [Agrees]⟩
theorem run_noDraw {p : Prog Z V α} (h : NoDraw p) (D : Log V) : run g p D = .pure (val g p, trace g p ++ D) := by
  induction p generalizing D with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask z k ih => exact (PMF.pure_bind _ _).trans ((ih _ (h _) _).trans (by simp [trace]))
theorem run_ask (z : Z) (k : V z → Prog Z V α) (D : Log V) : run g (.ask z k) D = run g (k (g z)) (⟨z, g z⟩ :: D) :=
  PMF.pure_bind _ _
theorem mean_fixed (p : Prog Z V α) (D : Log V) (φ : α → ℝ≥0∞) : mean (fixed g p) φ = mean (run g p D) fun r => φ r.1 := by
  induction p generalizing D with
  | ret a => simp [fixed, lawWith]
  | draw l k ih => simp only [fixed, lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b D
  | ask z k ih => rw [run_ask]; exact ih _ _
/-- No marked call, or few calls, in a trace. -/
theorem count_trace {o : Z → Bool} {p : Prog Z V α} {m : ℕ} (h : Law.Calls o p m) : (trace g p).countP (o ·.1) ≤ m := by
  induction p generalizing m with
  | ret a => exact Nat.zero_le _
  | draw p k ih => exact ih _ (h _ p.support_nonempty.some_mem)
  | ask z k ih =>
    have := ih _ (h.2 (g z)); have := h.1
    simp only [trace, List.countP_append, List.countP_singleton]
    cases e : o z <;> (simp_all; try omega)
theorem unmarked_trace {o : Z → Bool} {p : Prog Z V α} (h : Law.Calls o p 0) : ∀ e ∈ trace g p, o e.1 = false := by
  simpa using Nat.le_zero.1 (count_trace g h)
theorem length_trace {p : Prog Z V α} {m : ℕ} (h : Law.Calls (fun _ => true) p m) : (trace g p).length ≤ m := by
  simpa using count_trace g h
end Tables

variable (μ : PMF Ω) (g : Ω → (z : Z) → V z)
/-- The mean of f over the tables that give the answers of D. -/
def upon (D : Log V) (f : Ω → ℝ≥0∞) : ℝ≥0∞ := mean μ fun ω => ind (Agrees (g ω) D) * f ω
variable {μ g}
theorem upon_nil (f : Ω → ℝ≥0∞) : upon μ g [] f = mean μ f := by simp [upon]
theorem upon_mono {D : Log V} {f f' : Ω → ℝ≥0∞} (h : ∀ ω, Agrees (g ω) D → f ω ≤ f' ω) : upon μ g D f ≤ upon μ g D f' :=
  mean_mono _ fun ω _ => by
    by_cases a : Agrees (g ω) D
    · exact mul_le_mul_right (h ω a) _
    · simp [ind_neg a]
theorem upon_mono' {D : Log V} {f f' : Ω → ℝ≥0∞} (h : ∀ ω ∈ μ.support, f ω ≤ f' ω) : upon μ g D f ≤ upon μ g D f' :=
  mean_mono _ fun ω a => mul_le_mul_right (h ω a) _
theorem upon_congr {D : Log V} {f f' : Ω → ℝ≥0∞} (h : ∀ ω, Agrees (g ω) D → f ω = f' ω) : upon μ g D f = upon μ g D f' :=
  le_antisymm (upon_mono fun ω a => (h ω a).le) (upon_mono fun ω a => (h ω a).ge)
theorem upon_add (D : Log V) (f f' : Ω → ℝ≥0∞) : upon μ g D (fun ω => f ω + f' ω) = upon μ g D f + upon μ g D f' := by
  simp only [upon, mul_add, mean_add]
theorem upon_mul (D : Log V) (c : ℝ≥0∞) (f : Ω → ℝ≥0∞) : upon μ g D (fun ω => c * f ω) = c * upon μ g D f := by
  simp only [upon, mul_left_comm _ c, mean_mul]
theorem upon_const (D : Log V) (c : ℝ≥0∞) : upon μ g D (fun _ => c) = c * upon μ g D fun _ => 1 := by
  rw [← upon_mul]; simp
theorem upon_sum {ι : Type} (s : Finset ι) (D : Log V) (f : ι → Ω → ℝ≥0∞) :
    upon μ g D (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, upon μ g D (f i) := by
  simp only [upon, Finset.mul_sum, mean_sum]
theorem upon_mean (l : PMF β) (D : Log V) (f : β → Ω → ℝ≥0∞) :
    upon μ g D (fun ω => mean l (f · ω)) = mean l fun b => upon μ g D (f b) := by
  simp only [upon, ← mean_mul]; exact mean_comm _ _ _
theorem upon_ask (z : Z) (D : Log V) (f : V z → Ω → ℝ≥0∞) :
    upon μ g D (fun ω => f (g ω z) ω) = ∑' v, upon μ g (⟨z, v⟩ :: D) (f v) := by
  simp only [upon, mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ω => ?_
  rw [tsum_eq_single (g ω z) fun v hv => by rw [ind_neg fun h => hv ((agrees_cons _).1 h).1.symm]; simp]
  rw [ind_congr ((agrees_cons _).trans (and_iff_right rfl))]
/-- A bound that holds for each result and list of calls, in the mean over the tables that fit, holds for the run. -/
theorem upon_run (p : Prog Z V α) (D : Log V) {F F' : α × Log V → Ω → ℝ≥0∞}
    (h : ∀ r ω, Agrees (g ω) D → r ∈ (run (g ω) p D).support → upon μ g r.2 (F r) ≤ upon μ g r.2 (F' r)) :
    upon μ g D (fun ω => mean (run (g ω) p D) (F · ω)) ≤ upon μ g D fun ω => mean (run (g ω) p D) (F' · ω) := by
  induction p generalizing D with
  | ret a =>
    simp only [lawWith, mean_pure]
    by_cases e : ∃ ω, Agrees (g ω) D
    · exact e.elim fun ω a' => h (a, D) ω a' (by simp [lawWith])
    · exact upon_mono fun ω a => (e ⟨ω, a⟩).elim
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [upon_mean l D fun b ω => mean (run (g ω) (k b) D) (F · ω), upon_mean l D fun b ω => mean (run (g ω) (k b) D) (F' · ω)]
    exact mean_mono _ fun b hb => ih b D fun r ω a hr => h r ω a ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, hr⟩)
  | ask z k ih =>
    simp only [run_ask]
    rw [upon_ask z D fun v ω => mean (run (g ω) (k v) (⟨z, v⟩ :: D)) (F · ω),
      upon_ask z D fun v ω => mean (run (g ω) (k v) (⟨z, v⟩ :: D)) (F' · ω)]
    refine ENNReal.tsum_le_tsum fun v => ih v _ fun r ω a hr => ?_
    obtain ⟨e, a'⟩ := (agrees_cons _).1 a
    subst e
    exact h r ω a' (by rwa [run_ask])

/-- Some call after D meets `Hit` with the calls before it. -/
def Lucky (Hit : (Σ z, V z) → Log V → Prop) (D D' : Log V) : Prop := ∃ A e B, D' = A ++ e :: B ∧ D <:+ B ∧ Hit e B
theorem run_suffix (g : (z : Z) → V z) (p : Prog Z V α) (D : Log V) : ∀ r ∈ (run g p D).support, D <:+ r.2 := by
  induction p generalizing D with
  | ret a => intro r hr; obtain rfl : r = (a, D) := by simpa [lawWith] using hr
             exact List.suffix_refl _
  | draw l k ih => intro r hr; obtain ⟨b, _, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b D r hb
  | ask z k ih => intro r hr; rw [run_ask] at hr; exact (List.suffix_cons _ _).trans (ih _ _ r hr)
theorem upon_lucky {Hit : (Σ z, V z) → Log V → Prop} {o : Z → Bool} {δ : ℝ≥0∞} {N : ℕ}
    (h0 : ∀ e B, Hit e B → o e.1) (h : ∀ z B, B.length ≤ N → upon μ g B (fun ω => ind (Hit ⟨z, g ω z⟩ B)) ≤ δ * upon μ g B fun _ => 1)
    (p : Prog Z V α) (D : Log V) {m M : ℕ} (hm : Law.Calls o p m) (hM : Law.Calls (fun _ => true) p M) (hN : D.length + M ≤ N) :
    upon μ g D (fun ω => mean (run (g ω) p D) fun r => ind (Lucky Hit D r.2)) ≤ m * δ * upon μ g D fun _ => 1 := by
  induction p generalizing D m M with
  | ret a =>
    refine (upon_mono (f' := fun _ => 0) fun ω _ => ?_).trans (by simp [upon])
    simp only [lawWith, mean_pure]
    refine (ind_neg ?_).le
    rintro ⟨A, e, B, h1, h2, -⟩
    have := h2.length_le; have := congrArg List.length h1
    simp at this; omega
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [upon_mean l D fun b ω => mean (run (g ω) (k b) D) fun r => ind (Lucky Hit D r.2)]
    exact mean_le _ fun b hb => ih b D (hm b hb) (hM b hb) hN
  | ask z k ih =>
    have hM1 : 1 ≤ M := hM.1
    calc _ ≤ upon μ g D fun ω => ind (Hit ⟨z, g ω z⟩ D) +
          mean (run (g ω) (k (g ω z)) (⟨z, g ω z⟩ :: D)) fun r => ind (Lucky Hit (⟨z, g ω z⟩ :: D) r.2) := by
          refine upon_mono fun ω _ => ?_
          rw [run_ask, add_comm, ← mean_add_const]
          refine mean_mono _ fun r hr => (ind_mono ?_).trans (ind_or_le _ _)
          rintro ⟨A, e, B, h1, h2, h3⟩
          have s := run_suffix _ _ _ r hr
          have s' : e :: B <:+ r.2 := ⟨A, h1.symm⟩
          rcases List.suffix_or_suffix_of_suffix s s' with t | t
          · rcases List.suffix_cons_iff.1 t with t | t
            · obtain ⟨rfl, rfl⟩ := List.cons.inj t; exact .inr h3
            · exact .inl ⟨A, e, B, h1, t, h3⟩
          · have := t.eq_of_length_le (by simpa using h2.length_le)
            obtain ⟨rfl, rfl⟩ := List.cons.inj this; exact .inr h3
      _ ≤ (o z).toNat * δ * upon μ g D (fun _ => 1) + (m - (o z).toNat : ℕ) * δ * upon μ g D fun _ => 1 := by
          rw [upon_add]
          refine add_le_add ?_ ?_
          · cases e : o z
            · exact (upon_mono (f' := fun _ => 0) fun ω _ => (ind_neg fun x => by simpa [e] using h0 _ _ x).le).trans (by simp [upon])
            · simpa using h z D (by omega)
          · rw [upon_ask z D fun v ω => mean (run (g ω) (k v) (⟨z, v⟩ :: D)) fun r => ind (Lucky Hit (⟨z, v⟩ :: D) r.2),
              upon_ask z D fun _ _ => 1, ← ENNReal.tsum_mul_left]
            exact ENNReal.tsum_le_tsum fun v => ih v _ (hm.2 v) (hM.2 v) (by simp; omega)
      _ = _ := by rw [← add_mul, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hm.1]
end Vrf.Vole.Cipher
