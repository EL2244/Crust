import Vrf.Vole.AesHide.Proof.Frame
/-! # Members of traces, and programs that list their own calls -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk
open scoped ENNReal
variable {Z α β ι : Type} {V : Z → Type} (g : (z : Z) → V z) {e : Σ z, V z}

@[simp] theorem trace_ret (a : α) : trace g (.ret a) = [] := rfl
theorem mem_trace_each {n : ℕ} (f : Fin n → Prog Z V α) : e ∈ trace g (each n f) ↔ ∃ i, e ∈ trace g (f i) := by
  induction n with
  | zero => exact iff_of_false (fun h => nomatch h) (by simp)
  | succ n ih => simp [each, ih, Fin.exists_fin_succ, or_comm, trace_ret]
@[simp] theorem mem_trace_all [Fintype ι] (f : ι → Prog Z V α) : e ∈ trace g (all f) ↔ ∃ i, e ∈ trace g (f i) := by
  rw [all, trace_map, mem_trace_each]
  exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨Fintype.equivFin ι i, by simpa using h⟩⟩
theorem mem_trace_go {β : ι → Type} (f : (i : ι) → Prog Z V (β i)) (l : List ι) :
    e ∈ trace g (allD.go f l) ↔ ∃ i ∈ l, e ∈ trace g (f i) := by
  induction l with
  | nil => exact iff_of_false (fun h => nomatch h) (by simp)
  | cons a l ih => simp [allD.go, ih, or_comm, trace_ret]
@[simp] theorem mem_trace_allD {β : ι → Type} [Fintype ι] (f : (i : ι) → Prog Z V (β i)) :
    e ∈ trace g (allD f) ↔ ∃ i, e ∈ trace g (f i) := by simp [allD, mem_trace_go]
theorem trace_ite (c : Prop) [Decidable c] (p p' : Prog Z V α) :
    trace g (if c then p else p') = if c then trace g p else trace g p' := by split <;> rfl
/-- Tables that agree on the calls of a program give it the same run. -/
theorem trace_congr {g' : (z : Z) → V z} (p : Prog Z V α) (h : ∀ e ∈ trace g p, g' e.1 = g e.1) :
    val g' p = val g p ∧ trace g' p = trace g p := by
  induction p with
  | ret a => exact ⟨rfl, rfl⟩
  | draw l k ih => exact ih _ h
  | ask z k ih =>
    have a : g' z = g z := h ⟨z, g z⟩ (by simp [trace])
    have := ih (g z) fun e he => h e (by simp [trace, he])
    simp only [val_ask, trace, a, this, and_self]
theorem record_ask (z : Z) (k : V z → Prog Z V α) (L : Log V) :
    record (.ask z k) L = .ask z fun v => record (k v) (⟨z, v⟩ :: L) := rfl
theorem val_record (p : Prog Z V α) (L : Log V) : val g (record p L) = (val g p, trace g p ++ L) := by
  induction p generalizing L with
  | ret a => rfl
  | draw l k ih => exact ih _ _
  | ask z k ih => rw [record_ask, val_ask, ih]; simp [trace]
theorem noDraw_record {p : Prog Z V α} (h : NoDraw p) (L : Log V) : NoDraw (record p L) := by
  induction p generalizing L with
  | ret a => trivial
  | draw l k ih => exact h.elim
  | ask z k ih => exact fun v => ih v (h v) _
theorem mean_record (p : Prog Z V α) (L : Log V) {F : α × Log V → ℝ≥0∞} {F' : α → ℝ≥0∞} 
    (h : ∀ a ∈ (fixed g p).support, ∀ L, F (a, L) = F' a) :
    mean (fixed g (record p L)) F = mean (fixed g p) F' := by
  induction p generalizing L with
  | ret a => exact (mean_pure _ _).trans ((h a (by simp [fixed]) _).trans (mean_pure _ _).symm)
  | draw l k ih => exact (mean_bind _ _ _).trans ((mean_congr _ fun b hb => ih b L fun a ha =>
      h a ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, ha⟩)).trans (mean_bind _ _ _).symm)
  | ask z k ih => exact ih _ _ h
/-- With some points answered from a list, the calls that reach the tables are those at the other points. -/
theorem mem_trace_patch (s : (z : Z) → Option (V z)) (p : Prog Z V α) (L : Log V) :
    e ∈ trace g ((record p L).via fun z => (s z).elim (call z) pure) ↔
      e ∈ trace (fun z => (s z).getD (g z)) p ∧ s e.1 = none := by
  induction p generalizing L with
  | ret a => exact iff_of_false (fun h => nomatch h) fun h => nomatch h.1
  | draw l k ih => exact ih _ _
  | ask z k ih =>
    have : (record (.ask z k) L).via (fun z => (s z).elim (call z) pure) =
        (s z).elim (call z) pure >>= fun v => (record (k v) (⟨z, v⟩ :: L)).via fun z => (s z).elim (call z) pure := rfl
    rw [this, trace_bind, List.mem_append, ih, trace, List.mem_append, List.mem_singleton]
    cases hs : s z with
    | none => simp only [Option.elim_none, val_call, trace_call, List.mem_singleton, Option.getD_none, or_and_right]
              exact or_congr_right ⟨fun h => ⟨h, by rw [h]; exact hs⟩, And.left⟩
    | some v =>
      simp only [Option.elim_some, val_pure, trace_pure, List.not_mem_nil, or_false, Option.getD_some, or_and_right]
      exact ⟨.inl, fun h => h.elim id fun h => by obtain ⟨rfl, h⟩ := h; simp [hs] at h⟩
theorem length_trace_patch (s : (z : Z) → Option (V z)) (p : Prog Z V α) (L : Log V) :
    (trace g ((record p L).via fun z => (s z).elim (call z) pure)).length ≤ (trace (fun z => (s z).getD (g z)) p).length := by
  induction p generalizing L with
  | ret a => exact le_rfl
  | draw l k ih => exact ih _ _
  | ask z k ih =>
    have : (record (.ask z k) L).via (fun z => (s z).elim (call z) pure) =
        (s z).elim (call z) pure >>= fun v => (record (k v) (⟨z, v⟩ :: L)).via fun z => (s z).elim (call z) pure := rfl
    rw [this, trace_bind, trace, List.length_append, List.length_append]
    cases hs : s z with
    | none => exact Nat.add_le_add (ih _ _) le_rfl
    | some v => exact Nat.add_le_add (ih _ _) (Nat.zero_le _)
theorem val_patch (s : (z : Z) → Option (V z)) (z : Z) : val g ((s z).elim (call z) pure) = (s z).getD (g z) := by
  cases s z <;> rfl
theorem noDraw_patch (s : (z : Z) → Option (V z)) (z : Z) : NoDraw ((s z).elim (call z) pure : Prog Z V (V z)) := by
  cases s z
  · exact noDraw_call z
  · trivial
end Vrf.Vole.Cipher
