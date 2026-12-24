import Common.Tools.OracleTable
import Common.Threshold.Proof.Fixed
import Vrf.Vole.Statement.Protocol
/-! # The value of a program on tables

Rules for `val`, `NoDraw` and counts of calls under binds, `each`, `all` and `allD`, and the step from a run at fixed or lazy
oracles to `val`. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Function
variable {Z Z' α β ι : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z)

/-! ## Values -/
@[simp] theorem val_ret (a : α) : val g (.ret a) = a := rfl
@[simp] theorem val_pure (a : α) : val g (pure a) = a := rfl
@[simp] theorem val_ask (z : Z) (k : V z → Prog Z V α) : val g (.ask z k) = val g (k (g z)) := rfl
@[simp] theorem val_call (z : Z) : val g (call z) = g z := rfl
@[simp] theorem val_bind (p : Prog Z V α) (f : α → Prog Z V β) : val g (p >>= f) = val g (f (val g p)) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask z k ih => exact ih _
@[simp] theorem val_bind' (p : Prog Z V α) (f : α → Prog Z V β) : val g (p.bind f) = val g (f (val g p)) := val_bind g p f
@[simp] theorem val_map (f : α → β) (p : Prog Z V α) : val g (f <$> p) = f (val g p) := val_bind g p _
theorem val_ite (c : Prop) [Decidable c] (p p' : Prog Z V α) :
    val g (if c then p else p') = if c then val g p else val g p' := by split <;> rfl
@[simp] theorem val_each {n : ℕ} (f : Fin n → Prog Z V α) : val g (each n f) = fun i => val g (f i) := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih => funext i; cases i using Fin.cases <;> simp [each, ih]
@[simp] theorem val_all [Fintype ι] (f : ι → Prog Z V α) : val g (all f) = fun i => val g (f i) := by simp [all]
theorem val_go {β : ι → Type} (f : (i : ι) → Prog Z V (β i)) (l : List ι) :
    val g (allD.go f l) = fun i _ => val g (f i) := by
  induction l with
  | nil => funext i h; cases h
  | cons a l ih =>
    funext i h
    simp only [allD.go, val_bind, val_pure, ih]
    split
    · next e => subst e; rfl
    · rfl
@[simp] theorem val_allD {β : ι → Type} [Fintype ι] (f : (i : ι) → Prog Z V (β i)) :
    val g (allD f) = fun i => val g (f i) := by simp [allD, val_go]
/-- A program whose calls are answered by programs has its value on the tables of their values. -/
@[simp] theorem val_via (h : (z : Z') → Prog Z V (V' z)) (p : Prog Z' V' α) :
    val g (p.via h) = val (fun z => val g (h z)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask z k ih => exact (val_bind' g _ _).trans (ih _)
theorem val_leaves {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : P (val g p) := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)

/-! ## Programs that draw nothing -/
theorem noDraw_pure (a : α) : NoDraw (pure a : Prog Z V α) := trivial
theorem noDraw_call (z : Z) : NoDraw (call z : Prog Z V (V z)) := fun _ => trivial
theorem noDraw_bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact hp.elim
  | ask z k ih => exact fun v => ih v (hp v)
theorem noDraw_map {p : Prog Z V α} (f : α → β) (hp : NoDraw p) : NoDraw (f <$> p) := noDraw_bind hp fun _ => trivial
theorem noDraw_ite {c : Prop} [Decidable c] {p p' : Prog Z V α} (h : NoDraw p) (h' : NoDraw p') :
    NoDraw (if c then p else p') := by split <;> assumption
theorem noDraw_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (h 0) fun _ => noDraw_bind (ih fun i => h i.succ) fun _ => trivial
theorem noDraw_all [Fintype ι] {f : ι → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (all f) :=
  noDraw_map _ (noDraw_each fun _ => h _)
theorem noDraw_allD {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} (h : ∀ i, NoDraw (f i)) : NoDraw (allD f) := by
  refine noDraw_map _ ?_
  induction (univ : Finset ι).toList with
  | nil => trivial
  | cons a l ih => exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
theorem noDraw_via {h : (z : Z') → Prog Z V (V' z)} {p : Prog Z' V' α} (hh : ∀ z, NoDraw (h z)) (hp : NoDraw p) :
    NoDraw (p.via h) := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact hp.elim
  | ask z k ih => exact noDraw_bind (hh z) fun v => ih v (hp v)
theorem noDraw_of_plain {o : Z → Bool} {p : Prog Z V α} {k : ℕ} (h : Law.Plain o p k) : NoDraw p := by
  induction p generalizing k with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask z f ih => exact fun v => ih v (h.2.2 v)

/-! ## Fixed oracles -/
theorem fixed_eq_val {p : Prog Z V α} (h : NoDraw p) : fixed g p = .pure (val g p) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask z k ih => exact ih _ (h _)
theorem fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) :=
  Threshold.Witness.fixed_bind g p f
theorem fixed_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := Threshold.Witness.fixed_map g f p
theorem fixed_bind_val {p : Prog Z V α} (h : NoDraw p) (f : α → Prog Z V β) : fixed g (p >>= f) = fixed g (f (val g p)) := by
  rw [fixed_bind, fixed_eq_val g h, PMF.pure_bind]
theorem mem_fixed_bind {p : Prog Z V α} {f : α → Prog Z V β} {b : β} :
    b ∈ (fixed g (p >>= f)).support ↔ ∃ a ∈ (fixed g p).support, b ∈ (fixed g (f a)).support := by
  simp [fixed_bind]
theorem mem_fixed_val {p : Prog Z V α} (h : NoDraw p) {a : α} : a ∈ (fixed g p).support ↔ a = val g p := by
  simp [fixed_eq_val g h]
theorem val_mem_fixed (p : Prog Z V α) : val g p ∈ (fixed g p).support := by
  induction p with
  | ret a => simp [fixed]
  | draw p k ih => exact (PMF.mem_support_bind_iff ..).2 ⟨_, p.support_nonempty.some_mem, ih _⟩
  | ask z k ih => exact ih _

/-! ## Lazy oracles -/
/-- The tables g hold all values that T has kept. -/
def Extends (g : (z : Z) → V z) (T : Tab V) : Prop := ∀ z v, T z = some v → g z = v
variable {g} (ν : (z : Z) → PMF (V z))
theorem ro_keeps {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) (e : Extends g r.2) :
    Extends g T ∧ g z = r.1 := by
  obtain ⟨h, h'⟩ := mem_ro ν hr
  have hz : g z = r.1 := e z _ (by rw [h, update_self])
  refine ⟨fun y v hy => ?_, hz⟩
  by_cases c : y = z
  · subst c; rw [hz, h' v hy]
  · exact e y v (by rw [h, update_of_ne c, hy])
/-- A result that can occur at lazy oracles can occur at all tables that hold the values kept at the end. -/
theorem mem_fixed_of_ro {p : Prog Z V α} {T : Tab V} {r : α × Tab V} (hr : r ∈ (lawWith (ro ν) p T).support)
    (e : Extends g r.2) : Extends g T ∧ r.1 ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret a => obtain rfl : r = (a, T) := by simpa [lawWith] using hr
             exact ⟨e, by simp [fixed]⟩
  | draw p k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ⟨(ih b h).1, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, (ih b h).2⟩⟩
  | ask z k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e', h'⟩ := ih _ h
    obtain ⟨e'', hz⟩ := ro_keeps ν hb e'
    exact ⟨e'', by rw [fixed, hz]; exact h'⟩
theorem eq_val_of_ro {p : Prog Z V α} (h : NoDraw p) {T : Tab V} {r : α × Tab V} (hr : r ∈ (lawWith (ro ν) p T).support)
    (e : Extends g r.2) : r.1 = val g p := (mem_fixed_val g h).1 (mem_fixed_of_ro ν hr e).2
include ν in
theorem exists_extends (T : Tab V) : ∃ g, Extends g T :=
  ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v h => by simp [h]⟩

/-! ## Counts of calls -/
variable {o : Z → Bool}
theorem lawCalls_mono {p : Prog Z V α} {a b : ℕ} (h : Law.Calls o p a) (l : a ≤ b) : Law.Calls o p b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw p k ih => exact fun x hx => ih x (h x hx) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem lawCalls_bind {p : Prog Z V α} {f : α → Prog Z V β} {a b : ℕ} (hp : Law.Calls o p a) (hf : ∀ x, Law.Calls o (f x) b) :
    Law.Calls o (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact lawCalls_mono (hf x) (by omega)
  | draw p k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih =>
    have := hp.1
    exact ⟨by omega, fun r => lawCalls_mono (ih r (hp.2 r)) (by omega)⟩
theorem lawCalls_map {p : Prog Z V α} (f : α → β) {a : ℕ} (hp : Law.Calls o p a) : Law.Calls o (f <$> p) a :=
  lawCalls_bind (b := 0) hp fun _ => trivial
theorem calls_each_sum {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → ℕ} (h : ∀ i, (f i).Calls o (a i)) :
    (each n f).Calls o (∑ i, a i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (h 0).bind fun _ => (ih fun i => h i.succ).bind (b := 0) fun _ => trivial
theorem calls_all_sum [Fintype ι] {f : ι → Prog Z V α} {a : ι → ℕ} (h : ∀ i, (f i).Calls o (a i)) :
    (all f).Calls o (∑ i, a i) := by
  rw [← (Fintype.equivFin ι).symm.sum_comp]; exact (calls_each_sum fun _ => h _).map
theorem calls_allD_sum {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} {a : ι → ℕ} (h : ∀ i, (f i).Calls o (a i)) :
    (allD f).Calls o (∑ i, a i) := by
  rw [← Finset.sum_map_toList]
  refine Prog.Calls.map ?_
  induction (univ : Finset ι).toList with
  | nil => trivial
  | cons x l ih => exact (h x).bind fun _ => ih.bind (b := 0) fun _ => trivial
theorem calls_all [Fintype ι] {f : ι → Prog Z V α} {a : ℕ} (h : ∀ i, (f i).Calls o a) :
    (all f).Calls o (Fintype.card ι * a) := by simpa using calls_all_sum (a := fun _ => a) h
theorem calls_allD {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} {a : ℕ} (h : ∀ i, (f i).Calls o a) :
    (allD f).Calls o (Fintype.card ι * a) := by simpa using calls_allD_sum (a := fun _ => a) h
end Vrf.Vole
