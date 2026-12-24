import Shared.Cryptography.Ideal.Basic

/-!
# Algorithms with few queries, all from a given set

Our oracles charge a price for each query. An efficient algorithm makes few queries, and each of them is cheap.
-/

namespace Cryptography.QueryAlg
variable {Q R α β : Type} {ok ok' : Set Q} {A : QueryAlg Q R α} {m n : ℕ}

/-- The algorithm asks at most `n` queries, all of them in `ok`, whatever the answers are. -/
def AsksWithin (ok : Set Q) : QueryAlg Q R α → ℕ → Prop
  | ret _, _ => True
  | ask _ _, 0 => False
  | ask q k, n + 1 => q ∈ ok ∧ ∀ r, (k r).AsksWithin ok n

@[simp] theorem asksWithin_ret (a : α) : (ret a : QueryAlg Q R α).AsksWithin ok n := by simp [AsksWithin]

@[simp] theorem asksWithin_ask_zero (q : Q) (k : R → QueryAlg Q R α) : ¬(ask q k).AsksWithin ok 0 := id

@[simp] theorem asksWithin_ask_succ {q : Q} {k : R → QueryAlg Q R α} :
    (ask q k).AsksWithin ok (n + 1) ↔ q ∈ ok ∧ ∀ r, (k r).AsksWithin ok n := Iff.rfl

theorem AsksWithin.mono (h : A.AsksWithin ok m) (sub : ok ⊆ ok') (le : m ≤ n) : A.AsksWithin ok' n := by
  induction A generalizing m n with
  | ret a => simp
  | ask q k ih =>
    match m, n, h with
    | m + 1, n + 1, h => exact ⟨sub h.1, fun r => ih r (h.2 r) (by omega)⟩

protected theorem AsksWithin.bind {f : α → QueryAlg Q R β} (h : A.AsksWithin ok m)
    (hf : ∀ a, (f a).AsksWithin ok n) : (A.bind f).AsksWithin ok (m + n) := by
  induction A generalizing m with
  | ret a => exact (hf a).mono (fun _ => id) (by omega)
  | ask q k ih =>
    match m, h with
    | m + 1, h => exact Nat.add_right_comm m n 1 ▸ ⟨h.1, fun r => ih r (h.2 r)⟩

protected theorem AsksWithin.map (h : A.AsksWithin ok n) (f : α → β) : (A.map f).AsksWithin ok n :=
  h.bind (n := 0) fun _ => asksWithin_ret _

theorem AsksWithin.atMost (h : A.AsksWithin ok n) : A.AtMost n := by
  induction A generalizing n with
  | ret a => simp
  | ask q k ih => match n, h with | n + 1, h => exact fun r => ih r (h.2 r)

theorem AsksWithin.mem_of_asked (h : A.AsksWithin ok n) {O : Q → R} {q : Q} (hq : q ∈ A.asked O) : q ∈ ok := by
  induction A generalizing n with
  | ret a => simp at hq
  | ask q' k ih =>
    match n, h with
    | n + 1, h => exact (List.mem_cons.1 hq).elim (· ▸ h.1) (ih _ (h.2 _))

end Cryptography.QueryAlg

namespace EvaluationWithoutOT
open Cryptography (QueryAlg)
variable {Q R α β ι : Type} {ok ok' : Set Q} {m n : ℕ} {f : (Q → R) → α}

/-- This function of the oracle can be computed with at most `n` queries from `ok`. -/
def Queryable (ok : Set Q) (n : ℕ) (f : (Q → R) → α) : Prop :=
  ∃ A : QueryAlg Q R α, A.AsksWithin ok n ∧ ∀ O, A.run O = f O

namespace Queryable

theorem const (a : α) : Queryable ok n fun _ : Q → R => a := ⟨.ret a, by simp, fun _ => rfl⟩

theorem query {q : Q} (h : q ∈ ok) : Queryable ok 1 fun O : Q → R => O q :=
  ⟨.query q, ⟨h, by simp⟩, fun _ => rfl⟩

theorem run {A : QueryAlg Q R α} (h : A.AsksWithin ok n) : Queryable ok n fun O => A.run O := ⟨A, h, fun _ => rfl⟩

theorem mono (h : Queryable ok m f) (sub : ok ⊆ ok') (le : m ≤ n) : Queryable ok' n f :=
  h.imp fun _ hA => ⟨hA.1.mono sub le, hA.2⟩

theorem of_le (h : Queryable ok m f) (le : m ≤ n) : Queryable ok n f := h.mono (fun _ => id) le

theorem congr {g : (Q → R) → α} (h : Queryable ok n f) (e : ∀ O, f O = g O) : Queryable ok n g := funext e ▸ h

theorem bind {g : α → (Q → R) → β} (h : Queryable ok m f) (hg : ∀ a, Queryable ok n (g a)) :
    Queryable ok (m + n) fun O => g (f O) O := by
  obtain ⟨A, hA, eA⟩ := h
  choose B hB eB using hg
  exact ⟨A.bind B, hA.bind hB, fun O => by simp [eA, eB]⟩

theorem map (h : Queryable ok n f) (g : α → β) : Queryable ok n fun O => g (f O) :=
  h.bind (n := 0) fun a => const (g a)

theorem pair {g : (Q → R) → β} (h : Queryable ok m f) (hg : Queryable ok n g) :
    Queryable ok (m + n) fun O => (f O, g O) :=
  h.bind fun a => hg.map (a, ·)

/-- Computation is free, so whatever is determined by a queryable function is queryable. -/
theorem of_determined [Nonempty β] {g : (Q → R) → β} (h : Queryable ok n f) (det : g.FactorsThrough f) :
    Queryable ok n g := by
  obtain ⟨e, rfl⟩ := (Function.factorsThrough_iff g).1 det
  exact h.map e

theorem list {g : ι → (Q → R) → α} (l : List ι) (h : ∀ i ∈ l, Queryable ok n (g i)) :
    Queryable ok (l.length * n) fun O => l.map (g · O) := by
  induction l with
  | nil => exact const _
  | cons i l ih =>
    exact (((h i (by simp)).pair (ih fun j hj => h j (by simp [hj]))).map fun x => x.1 :: x.2).of_le
      (by simp [Nat.add_mul, Nat.add_comm])

/-- A function that depends only on the answers to a fixed set of queries. -/
theorem of_finset [Nonempty α] (s : Finset Q) (sub : ∀ q ∈ s, q ∈ ok) (dep : DependsOn f s) :
    Queryable ok s.card f :=
  ((list s.toList fun q hq => query (R := R) (sub q (by simpa using hq))).of_determined fun _ _ e =>
    dep fun q hq => List.map_inj_left.1 e q (by simpa using hq)).of_le (by simp)

/-- A second algorithm needs to be efficient only on the outputs that the first can have. -/
theorem andThen [Nonempty β] {g : α → (Q → R) → β} (h : Queryable ok m f) (hg : ∀ O, Queryable ok n (g (f O))) :
    Queryable ok (m + n) fun O => g (f O) O := by
  classical
  refine (h.bind (g := fun a O => if ∃ O', f O' = a then g a O else Classical.ofNonempty) fun a => ?_).congr
    fun O => ite_eq_left ⟨O, rfl⟩
  by_cases e : ∃ O', f O' = a <;> simp only [e, ite_true, ite_false]
  exacts [e.elim fun O e => e ▸ hg O, .const _]

/-- Each query of one algorithm may be answered by another algorithm. -/
theorem through {X Y : Type} {ok' : Set X} {g : (X → Y) → β} {F : (Q → R) → X → Y} (h : Queryable ok' m g)
    (hF : ∀ z ∈ ok', Queryable ok n (F · z)) : Queryable ok (m * n) fun O => g (F O) := by
  obtain ⟨A, within, computes⟩ := h
  obtain rfl := funext computes
  clear computes
  induction A generalizing m with
  | ret a => exact .const a
  | ask z k ih =>
    match m, within with
    | m + 1, within =>
      exact ((hF z within.1).bind fun r => ih r (within.2 r)).of_le (by rw [Nat.succ_mul, Nat.add_comm])

end Queryable

/-- `φ O` is the mean output, in [0, 1], of a randomized algorithm that makes at most `n` queries from `ok`. -/
def IsExperiment (ok : Set Q) (n : ℕ) (φ : (Q → R) → ℝ) : Prop :=
  ∃ G : Law ((Q → R) → ℝ), (∀ g ∈ G.support, Queryable ok n g ∧ ∀ O, 0 ≤ g O ∧ g O ≤ 1) ∧ ∀ O, φ O = G.ex (· O)

theorem IsExperiment.mono {φ : (Q → R) → ℝ} (h : IsExperiment ok m φ) (sub : ok ⊆ ok') (le : m ≤ n) :
    IsExperiment ok' n φ :=
  h.imp fun _ => And.imp_left fun each g hg => (each g hg).imp_left (·.mono sub le)

end EvaluationWithoutOT
