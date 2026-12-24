import Shared.Cryptography.Ideal.Simulation

/-! # Sets of queries of bounded cost, and tuples of algorithms -/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical

variable {Q Q' R α : Type} {cost : Q → ℕ} {D D' : Q → Prop} {m n t : ℕ}

/-- The queries in `D` cost at most `n` in all. -/
def Within (cost : Q → ℕ) (D : Q → Prop) (n : ℕ) : Prop := ∃ l : List Q, (l.map cost).sum ≤ n ∧ ∀ q, D q → q ∈ l

namespace Within

theorem empty (h : ∀ q, ¬D q) : Within cost D n := ⟨[], Nat.zero_le _, fun q hq => (h q hq).elim⟩

theorem single (q : Q) : Within cost (· = q) (cost q) := ⟨[q], by simp, by simp⟩

theorem mono (h : Within cost D m) (sub : ∀ q, D' q → D q) (le : m ≤ n) : Within cost D' n :=
  h.imp fun _ hl => ⟨hl.1.trans le, fun q hq => hl.2 q (sub q hq)⟩

theorem or (h : Within cost D m) (h' : Within cost D' n) : Within cost (fun q => D q ∨ D' q) (m + n) := by
  obtain ⟨l, hl, mem⟩ := h
  obtain ⟨l', hl', mem'⟩ := h'
  exact ⟨l ++ l', by simpa using Nat.add_le_add hl hl', fun q hq => List.mem_append.2 (hq.imp (mem q) (mem' q))⟩

/-- Each query leads to queries of at most `c` times its cost. -/
theorem bind {cost' : Q' → ℕ} {E : Q → Q' → Prop} {c : ℕ} (h : Within cost D n)
    (each : ∀ q, D q → Within cost' (E q) (c * cost q)) : Within cost' (fun q' => ∃ q, D q ∧ E q q') (c * n) := by
  obtain ⟨l, hl, mem⟩ := h
  have (l : List Q) : Within cost' (fun q' => ∃ q ∈ l, D q ∧ E q q') (c * (l.map cost).sum) := by
    induction l with
    | nil => exact empty (by simp)
    | cons p l ih =>
      have head : Within cost' (fun q' => D p ∧ E p q') (c * cost p) := by
        by_cases hp : D p
        · exact (each p hp).mono (fun _ h => h.2) le_rfl
        · exact empty fun _ h => hp h.1
      exact (head.or ih).mono (by simp) (by simp [Nat.mul_add])
  exact (this l).mono (fun q' ⟨q, hq⟩ => ⟨q, mem q hq.1, hq⟩) (Nat.mul_le_mul_left _ hl)

theorem exists_fin {E : Fin t → Q → Prop} (h : ∀ i, Within cost (E i) n) :
    Within cost (fun q => ∃ i, E i q) (t * n) := by
  induction t with
  | zero => exact empty fun _ ⟨i, _⟩ => i.elim0
  | succ t ih =>
    exact ((h 0).or (ih fun i => h i.succ)).mono (fun q => Fin.exists_fin_succ.1) (by rw [Nat.succ_mul]; omega)

theorem asked {A : QueryAlg Q R α} (h : A.CostsAtMost cost n) (O : Q → R) : Within cost (· ∈ A.asked O) n :=
  ⟨_, h.sum_le O, fun _ h => h⟩

theorem finset (s : Finset Q) : Within cost (· ∈ s) (∑ q ∈ s, cost q) := ⟨s.toList, by simp, by simp⟩

theorem sum_le (h : Within cost D n) {s : Finset Q} (sub : ∀ q ∈ s, D q) : ∑ q ∈ s, cost q ≤ n := by
  obtain ⟨l, hl, mem⟩ := h
  calc _ ≤ ∑ q ∈ l.toFinset, cost q := Finset.sum_le_sum_of_subset fun q hq => List.mem_toFinset.2 (mem q (sub q hq))
    _ ≤ (l.map cost).sum := (l.dedup_sublist.map cost).sum_le_sum fun _ _ => Nat.zero_le _
    _ ≤ n := hl

theorem cost_le (h : Within cost D n) {q : Q} (hq : D q) : cost q ≤ n := by
  simpa using h.sum_le (s := {q}) (by simpa using hq)

end Within

/-- Run `t` algorithms, one after another. -/
def tuple : {t : ℕ} → (Fin t → QueryAlg Q R α) → QueryAlg Q R (Fin t → α)
  | 0, _ => .ret Fin.elim0
  | _ + 1, A => (A 0).bind fun a => (tuple fun i => A i.succ).map fun rest => Fin.cons a rest

variable {O : Q → R}

@[simp] theorem run_tuple (A : Fin t → QueryAlg Q R α) : (tuple A).run O = fun i => (A i).run O := by
  induction t with
  | zero => exact funext fun i => i.elim0
  | succ t ih => exact funext fun i => by cases i using Fin.cases <;> simp [tuple, ih]

@[simp] theorem mem_asked_tuple (A : Fin t → QueryAlg Q R α) (q : Q) :
    q ∈ (tuple A).asked O ↔ ∃ i, q ∈ (A i).asked O := by
  induction t with
  | zero => simp [tuple]
  | succ t ih => simp [tuple, ih, Fin.exists_fin_succ]

theorem costsAtMost_tuple {A : Fin t → QueryAlg Q R α} (h : ∀ i, (A i).CostsAtMost cost n) :
    (tuple A).CostsAtMost cost (t * n) := by
  induction t with
  | zero => trivial
  | succ t ih => exact ((h 0).bind fun _ => (ih fun i => h i.succ).map _).mono (by rw [Nat.succ_mul]; omega)

/-- Serving each call that `A` can afford at `c` times its price multiplies the cost by `c`. -/
theorem costsAtMost_subst {R' : Type} {cost' : Q' → ℕ} {A : QueryAlg Q R α} {C : Q → QueryAlg Q' R' R} {c : ℕ}
    (h : A.CostsAtMost cost n) (each : ∀ q, cost q ≤ n → (C q).CostsAtMost cost' (c * cost q)) :
    (A.subst C).CostsAtMost cost' (c * n) := by
  induction A generalizing n with
  | ret a => trivial
  | ask q k ih =>
    refine ((each q h.1).bind fun r => ih r (h.2 r) fun q' le => each q' (by omega)).mono ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' h.1]

/-- An algorithm that remembers its answers pays only once for each query. -/
theorem exists_remembering [Nonempty R] {A : QueryAlg Q R α} (cheap : ∀ O, Within cost (· ∈ A.asked O) n) :
    ∃ B : QueryAlg Q R α, B.CostsAtMost cost n ∧ ∀ O, B.run O = A.run O := by
  obtain ⟨B, irredundant, -, same⟩ := QueryAlg.exists_irredundant A Set.univ
  refine ⟨B.cutOff cost (A.run fun _ => Classical.arbitrary R) n, QueryAlg.costsAtMost_cutOff .., fun O => ?_⟩
  refine (QueryAlg.cutOff_of_le _ ?_).1.trans (same O trivial).1
  rw [← List.sum_toFinset _ (irredundant.nodup O)]
  exact (cheap O).sum_le fun q mem => (same O trivial).2.subset (List.mem_toFinset.1 mem)

end Garbling.Separation
