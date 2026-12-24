import Shared.Cryptography.Definitions.Transcripts

/-!
# Rules for query algorithms

How outputs, queries and budgets behave under sequencing, and locality: a run depends only on the answers that it sees.
-/

noncomputable section
namespace Cryptography

variable {Q R α β γ : Type} {O O' : Q → R}

@[simp] theorem agrees_nil : Agrees O [] := nofun
@[simp] theorem agrees_cons {p : Q × R} {τ} : Agrees O (p :: τ) ↔ O p.1 = p.2 ∧ Agrees O τ := List.forall_mem_cons
@[simp] theorem agrees_append {σ τ : List (Q × R)} : Agrees O (σ ++ τ) ↔ Agrees O σ ∧ Agrees O τ :=
  List.forall_mem_append

namespace QueryAlg

/-- Apply `f` to the output. -/
protected def map (f : α → β) (A : QueryAlg Q R α) : QueryAlg Q R β := A.bind fun a => ret (f a)

@[simp] theorem ret_bind (a : α) (f : α → QueryAlg Q R β) : (ret a).bind f = f a := rfl
@[simp] theorem ask_bind (q : Q) (k : R → QueryAlg Q R α) (f : α → QueryAlg Q R β) :
    (ask q k).bind f = ask q fun r => (k r).bind f := rfl
@[simp] theorem bind_ret (A : QueryAlg Q R α) : A.bind ret = A := by induction A <;> simp [*]
protected theorem bind_assoc (A : QueryAlg Q R α) (f : α → QueryAlg Q R β) (g : β → QueryAlg Q R γ) :
    (A.bind f).bind g = A.bind fun a => (f a).bind g := by induction A <;> simp [*]

@[simp] theorem pure_eq (a : α) : (pure a : QueryAlg Q R α) = ret a := rfl
@[simp] theorem bind_eq (A : QueryAlg Q R α) (f : α → QueryAlg Q R β) : A >>= f = A.bind f := rfl
@[simp] theorem map_eq (A : QueryAlg Q R α) (f : α → β) : f <$> A = A.map f := rfl

instance : LawfulMonad (QueryAlg Q R) :=
  LawfulMonad.mk' _ (fun A => bind_ret A) (fun _ _ => rfl) fun A f g => QueryAlg.bind_assoc A f g

/-! ## Outputs and queries -/

@[simp] theorem run_ret (a : α) : (ret a).run O = a := rfl
@[simp] theorem run_ask (q : Q) (k : R → QueryAlg Q R α) : (ask q k).run O = (k (O q)).run O := rfl
@[simp] theorem run_query (q : Q) : (query q).run O = O q := rfl
@[simp] theorem run_bind (A : QueryAlg Q R α) (f : α → QueryAlg Q R β) : (A.bind f).run O = (f (A.run O)).run O := by
  induction A <;> simp [*]
@[simp] theorem run_map (A : QueryAlg Q R α) (f : α → β) : (A.map f).run O = f (A.run O) := run_bind ..

@[simp] theorem asked_ret (a : α) : (ret a).asked O = [] := rfl
@[simp] theorem asked_ask (q : Q) (k : R → QueryAlg Q R α) : (ask q k).asked O = q :: (k (O q)).asked O := rfl
@[simp] theorem asked_query (q : Q) : (query q).asked O = [q] := rfl
@[simp] theorem asked_bind (A : QueryAlg Q R α) (f : α → QueryAlg Q R β) :
    (A.bind f).asked O = A.asked O ++ (f (A.run O)).asked O := by induction A <;> simp [*]
@[simp] theorem asked_map (A : QueryAlg Q R α) (f : α → β) : (A.map f).asked O = A.asked O := by simp [QueryAlg.map]

@[simp] theorem trace_ret (a : α) : (ret a).trace O = [] := rfl
@[simp] theorem trace_ask (q : Q) (k : R → QueryAlg Q R α) : (ask q k).trace O = (q, O q) :: (k (O q)).trace O := rfl
@[simp] theorem trace_query (q : Q) : (query q).trace O = [(q, O q)] := rfl
@[simp] theorem trace_bind (A : QueryAlg Q R α) (f : α → QueryAlg Q R β) :
    (A.bind f).trace O = A.trace O ++ (f (A.run O)).trace O := by simp [trace]
@[simp] theorem trace_map (A : QueryAlg Q R α) (f : α → β) : (A.map f).trace O = A.trace O := by simp [trace]
@[simp] theorem length_trace (A : QueryAlg Q R α) : (A.trace O).length = (A.asked O).length := List.length_map _
@[simp] theorem map_fst_trace (A : QueryAlg Q R α) : (A.trace O).map Prod.fst = A.asked O := by
  induction A <;> simp [*]
theorem mem_trace {A : QueryAlg Q R α} {p : Q × R} : p ∈ A.trace O ↔ p.1 ∈ A.asked O ∧ O p.1 = p.2 :=
  List.mem_map.trans ⟨fun ⟨_, h, e⟩ => e ▸ ⟨h, rfl⟩, fun ⟨h, e⟩ => ⟨p.1, h, Prod.ext rfl e⟩⟩

/-! ## Locality -/

variable {A : QueryAlg Q R α}

theorem agrees_trace_iff : Agrees O' (A.trace O) ↔ ∀ q ∈ A.asked O, O' q = O q := List.forall_mem_map
@[simp] theorem agrees_trace (A : QueryAlg Q R α) (O : Q → R) : Agrees O (A.trace O) :=
  agrees_trace_iff.2 fun _ _ => rfl

/-- A trace occurs exactly when the oracle agrees with it. -/
theorem trace_eq_iff : A.trace O' = A.trace O ↔ Agrees O' (A.trace O) := by
  refine ⟨fun h => h ▸ A.agrees_trace O', fun h => ?_⟩
  induction A with
  | ret a => rfl
  | ask q k ih =>
    obtain ⟨e : O' q = O q, rest⟩ := agrees_cons.1 h
    rw [trace_ask, trace_ask, e, ih _ rest]

theorem trace_congr (h : ∀ q ∈ A.asked O, O' q = O q) : A.trace O' = A.trace O :=
  trace_eq_iff.2 (agrees_trace_iff.2 h)

theorem asked_congr (h : ∀ q ∈ A.asked O, O' q = O q) : A.asked O' = A.asked O := by
  rw [← map_fst_trace, trace_congr h, map_fst_trace]

theorem run_congr (h : ∀ q ∈ A.asked O, O' q = O q) : A.run O' = A.run O := by
  induction A with
  | ret a => rfl
  | ask q k ih =>
    obtain ⟨e, rest⟩ := List.forall_mem_cons.1 h
    rw [run_ask, run_ask, e, ih _ rest]

theorem run_eq_of_trace_eq (h : A.trace O' = A.trace O) : A.run O' = A.run O :=
  run_congr (agrees_trace_iff.1 (trace_eq_iff.1 h))

/-- If two oracles differ only at bad queries, then a bad query is asked in both runs or in neither. -/
theorem exists_asked_congr {bad : Q → Prop} (h : ∀ q, ¬bad q → O' q = O q) :
    (∃ q ∈ A.asked O', bad q) ↔ ∃ q ∈ A.asked O, bad q := by
  induction A with
  | ret a => rfl
  | ask q k ih => by_cases hq : bad q <;> simp [hq, h q, ih]

/-! ## Budgets -/

variable {m n : ℕ} {cost cost' : Q → ℕ}

@[simp] theorem atMost_ret (a : α) : (ret a : QueryAlg Q R α).AtMost n := by simp [AtMost]
@[simp] theorem atMost_ask_zero (q : Q) (k : R → QueryAlg Q R α) : ¬(ask q k).AtMost 0 := by simp [AtMost]
@[simp] theorem atMost_ask_succ {q : Q} {k : R → QueryAlg Q R α} : (ask q k).AtMost (n + 1) ↔ ∀ r, (k r).AtMost n := by
  simp [AtMost]
@[simp] theorem atMost_query (q : Q) : (query q : QueryAlg Q R R).AtMost (n + 1) := by simp [query]
@[simp] theorem costsAtMost_ret (a : α) : (ret a : QueryAlg Q R α).CostsAtMost cost n := trivial
@[simp] theorem costsAtMost_ask {q : Q} {k : R → QueryAlg Q R α} :
    (ask q k).CostsAtMost cost n ↔ cost q ≤ n ∧ ∀ r, (k r).CostsAtMost cost (n - cost q) := Iff.rfl
@[simp] theorem costsAtMost_query {q : Q} : (query q : QueryAlg Q R R).CostsAtMost cost n ↔ cost q ≤ n := by
  simp [query]

theorem atMost_iff_costsAtMost : A.AtMost n ↔ A.CostsAtMost (fun _ => 1) n := by
  induction A generalizing n with
  | ret a => simp
  | ask q k ih => cases n <;> simp [-atMost_ask_succ, atMost_ask_succ (k := k), ← ih]

theorem CostsAtMost.of_le (h : A.CostsAtMost cost m) (cheaper : ∀ q, cost' q ≤ cost q) (le : m ≤ n) :
    A.CostsAtMost cost' n := by
  induction A generalizing m n with
  | ret a => trivial
  | ask q k ih =>
    have := cheaper q
    have := h.1
    exact ⟨by omega, fun r => ih r (h.2 r) (by omega)⟩

theorem CostsAtMost.mono (h : A.CostsAtMost cost m) (le : m ≤ n) : A.CostsAtMost cost n := h.of_le (fun _ => le_rfl) le

theorem CostsAtMost.add (h : A.CostsAtMost cost m) (h' : A.CostsAtMost cost' n) :
    A.CostsAtMost (fun q => cost q + cost' q) (m + n) := by
  induction A generalizing m n with
  | ret a => trivial
  | ask q k ih =>
    have := h.1
    have := h'.1
    exact costsAtMost_ask.2 ⟨by omega, fun r => (ih r (h.2 r) (h'.2 r)).mono (by omega)⟩

protected theorem CostsAtMost.bind {f : α → QueryAlg Q R β} (h : A.CostsAtMost cost m)
    (hf : ∀ a, (f a).CostsAtMost cost n) : (A.bind f).CostsAtMost cost (m + n) := by
  induction A generalizing m with
  | ret a => exact (hf a).mono (Nat.le_add_left n m)
  | ask q k ih =>
    have := h.1
    exact ⟨by omega, fun r => (ih r (h.2 r)).mono (by omega)⟩

protected theorem CostsAtMost.map (h : A.CostsAtMost cost n) (f : α → β) : (A.map f).CostsAtMost cost n :=
  h.bind (n := 0) fun _ => trivial

theorem CostsAtMost.sum_le (h : A.CostsAtMost cost n) (O : Q → R) : ((A.asked O).map cost).sum ≤ n := by
  induction A generalizing n with
  | ret a => simp
  | ask q k ih =>
    have := h.1
    have := ih (O q) (h.2 _)
    rw [asked_ask, List.map_cons, List.sum_cons]
    omega

theorem AtMost.mono (h : A.AtMost m) (le : m ≤ n) : A.AtMost n :=
  atMost_iff_costsAtMost.2 ((atMost_iff_costsAtMost.1 h).mono le)

protected theorem AtMost.bind {f : α → QueryAlg Q R β} (h : A.AtMost m) (hf : ∀ a, (f a).AtMost n) :
    (A.bind f).AtMost (m + n) :=
  atMost_iff_costsAtMost.2 ((atMost_iff_costsAtMost.1 h).bind fun a => atMost_iff_costsAtMost.1 (hf a))

protected theorem AtMost.map (h : A.AtMost n) (f : α → β) : (A.map f).AtMost n := h.bind (n := 0) fun _ => atMost_ret _

theorem AtMost.length_le (h : A.AtMost n) (O : Q → R) : (A.asked O).length ≤ n := by
  simpa using (atMost_iff_costsAtMost.1 h).sum_le O

theorem AtMost.length_trace_le (h : A.AtMost n) (O : Q → R) : (A.trace O).length ≤ n :=
  A.length_trace.trans_le (h.length_le O)

theorem AtMost.card_le [DecidableEq Q] (h : A.AtMost n) (O : Q → R) : (A.asked O).toFinset.card ≤ n :=
  (List.toFinset_card_le _).trans (h.length_le O)

end QueryAlg
end Cryptography
