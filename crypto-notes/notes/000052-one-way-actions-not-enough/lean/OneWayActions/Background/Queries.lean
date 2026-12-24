import Shared.Cryptography.Ideal.Simulation

/-! # The cost of one query, and algorithms that ask a list of queries -/

namespace OneWayActions
open Cryptography

variable {Q R : Type}

/-- No query costs more than the whole algorithm. -/
theorem cost_le_of_asked {α : Type} {A : QueryAlg Q R α} {cost : Q → ℕ} {n : ℕ} (cheap : A.CostsAtMost cost n) {O : Q → R}
    {q : Q} (asked : q ∈ A.asked O) : cost q ≤ n :=
  (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem asked)).trans (cheap.sum_le O)

/-- The algorithm that asks the listed queries, and returns them with their answers. -/
def askAll : List Q → QueryAlg Q R (List (Q × R))
  | [] => .ret []
  | q :: l => .ask q fun r => (askAll l).map ((q, r) :: ·)

@[simp] theorem run_askAll (O : Q → R) (l : List Q) : (askAll l).run O = l.map fun q => (q, O q) := by
  induction l <;> simp_all [askAll]

@[simp] theorem asked_askAll (O : Q → R) (l : List Q) : (askAll l).asked O = l := by
  induction l <;> simp_all [askAll]

theorem costsAtMost_askAll (cost : Q → ℕ) {c : ℕ} {l : List Q} (h : ∀ q ∈ l, cost q ≤ c) :
    (askAll l : QueryAlg Q R _).CostsAtMost cost (l.length * c) := by
  induction l with
  | nil => trivial
  | cons q l ih =>
    have first := h q List.mem_cons_self
    rw [List.length_cons, Nat.succ_mul]
    exact ⟨by omega, fun r => ((ih fun q mem => h q (List.mem_cons_of_mem _ mem)).map _).mono (by omega)⟩

theorem atMost_askAll (l : List Q) : (askAll l : QueryAlg Q R _).AtMost l.length :=
  QueryAlg.atMost_iff_costsAtMost.2 ((costsAtMost_askAll _ fun _ _ => le_rfl).mono (Nat.mul_one _).le)

/-- The algorithm that asks a finite family of queries, and returns the family of answers. -/
noncomputable def askEach {ι : Type} [Fintype ι] [Nonempty R] (f : ι → Q) : QueryAlg Q R (ι → R) :=
  (askAll (Finset.univ.toList.map f)).map fun answers i => Classical.epsilon fun r => (f i, r) ∈ answers

variable {ι : Type} [Fintype ι] [Nonempty R]

@[simp] theorem run_askEach (O : Q → R) (f : ι → Q) : (askEach f).run O = fun i => O (f i) := by
  funext i
  have mem := Classical.epsilon_spec (p := fun r => (f i, r) ∈ (Finset.univ.toList.map f).map fun q => (q, O q))
    ⟨O (f i), List.mem_map.2 ⟨f i, by simp, rfl⟩⟩
  obtain ⟨q, -, eq⟩ := List.mem_map.1 mem
  rw [askEach, QueryAlg.run_map, run_askAll]
  exact (Prod.mk.inj eq).2.symm.trans (congrArg O (Prod.mk.inj eq).1)

theorem costsAtMost_askEach (cost : Q → ℕ) {c : ℕ} {f : ι → Q} (h : ∀ i, cost (f i) ≤ c) :
    (askEach f : QueryAlg Q R _).CostsAtMost cost (Fintype.card ι * c) :=
  ((costsAtMost_askAll cost (c := c) (by simpa using h)).map _).mono (by simp)

end OneWayActions
