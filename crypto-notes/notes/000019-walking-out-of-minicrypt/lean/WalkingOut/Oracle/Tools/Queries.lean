import Mathlib
import Shared.Cryptography.Ideal.Simulation

/-!
# Algorithms that ask only certain queries

A `QueryAlg` is an algorithm of which only the queries are counted. The library's `A.AtMost N` bounds their number. In
Section 10 their kind matters too, since a small circuit cannot ask a long query.
-/

namespace Cryptography.QueryAlg
variable {Q R α β : Type} {T T' : Q → Prop} {A : QueryAlg Q R α} {O O' : Q → R} {q : Q}

/-- Whatever the answers are, all the queries satisfy `T`. -/
def Within (T : Q → Prop) : QueryAlg Q R α → Prop
  | ret _ => True
  | ask q k => T q ∧ ∀ r, (k r).Within T

@[simp] theorem within_ret (a : α) : (ret a : QueryAlg Q R α).Within T := trivial

@[simp] theorem within_ask {k : R → QueryAlg Q R α} : (ask q k).Within T ↔ T q ∧ ∀ r, (k r).Within T := Iff.rfl

theorem within_query (h : T q) : (query q : QueryAlg Q R R).Within T := ⟨h, fun _ => trivial⟩

theorem Within.mono (h : A.Within T) (more : ∀ q, T q → T' q) : A.Within T' := by
  induction A with
  | ret => trivial
  | ask q k ih => exact ⟨more q h.1, fun r => ih r (h.2 r)⟩

protected theorem Within.bind {f : α → QueryAlg Q R β} (h : A.Within T) (next : ∀ a, (f a).Within T) :
    (A.bind f).Within T := by
  induction A with
  | ret a => exact next a
  | ask q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

protected theorem Within.map (h : A.Within T) (f : α → β) : (A.map f).Within T := h.bind fun _ => trivial

theorem Within.of_asked (h : A.Within T) (mem : q ∈ A.asked O) : T q := by
  induction A with
  | ret => cases mem
  | ask q' k ih => exact (List.mem_cons.1 mem).elim (· ▸ h.1) (ih _ (h.2 _))

theorem Within.run_congr (h : A.Within T) (same : ∀ q, T q → O' q = O q) : A.run O' = A.run O :=
  QueryAlg.run_congr fun q mem => same q (h.of_asked mem)

end Cryptography.QueryAlg

namespace WalkingOut.Oracle
open Cryptography QueryAlg
variable {X Y Q R Q' R' α β : Type} {O : X → Q → R} {T : Q → Prop} {M N : ℕ} {f : X → α}

/-- One algorithm computes `f x` from the oracle `O x`, for every `x`, with at most `N` queries that all satisfy `T`.
This is the library's `HasQueries`, for a family of oracles and a kind of query. The rules below make it unnecessary to
write the algorithm down. -/
def ByQueries (O : X → Q → R) (T : Q → Prop) (N : ℕ) (f : X → α) : Prop :=
  ∃ A : QueryAlg Q R α, A.AtMost N ∧ A.Within T ∧ ∀ x, A.run (O x) = f x

namespace ByQueries

theorem const (a : α) : ByQueries O T N fun _ => a := ⟨ret a, atMost_ret a, trivial, fun _ => rfl⟩

theorem query {q : Q} (h : T q) : ByQueries O T 1 fun x => O x q :=
  ⟨.query q, atMost_query q, within_query h, fun _ => rfl⟩

theorem mono (h : ByQueries O T M f) (le : M ≤ N) : ByQueries O T N f := h.imp fun _ => And.imp_left (·.mono le)

theorem congr {g : X → α} (h : ByQueries O T N f) (same : ∀ x, g x = f x) : ByQueries O T N g := funext same ▸ h

theorem map (h : ByQueries O T N f) (g : α → β) : ByQueries O T N fun x => g (f x) :=
  let ⟨A, few, allowed, computes⟩ := h
  ⟨A.map g, few.map g, allowed.map g, by simp [computes]⟩

theorem comp (h : ByQueries O T N f) (φ : Y → X) : ByQueries (fun y => O (φ y)) T N fun y => f (φ y) :=
  let ⟨A, few, allowed, computes⟩ := h
  ⟨A, few, allowed, fun y => computes (φ y)⟩

/-- Compute `f`, and go on in a way that depends on its value. -/
theorem bind [Nonempty β] {g : α → X → β} (h : ByQueries O T M f) (next : ∀ x, ByQueries O T N (g (f x))) :
    ByQueries O T (M + N) fun x => g (f x) x := by
  obtain ⟨A, few, allowed, computes⟩ := h
  have (a : α) : ∃ B : QueryAlg Q R β, B.AtMost N ∧ B.Within T ∧ ∀ x, f x = a → B.run (O x) = g a x := by
    by_cases occurs : ∃ x, f x = a
    · obtain ⟨x, rfl⟩ := occurs
      obtain ⟨B, few, allowed, computes⟩ := next x
      exact ⟨B, few, allowed, fun x _ => computes x⟩
    · exact ⟨ret (Classical.arbitrary β), atMost_ret _, trivial, fun x e => (occurs ⟨x, e⟩).elim⟩
  choose B few' allowed' computes' using this
  exact ⟨A.bind B, few.bind few', allowed.bind allowed', fun x => by rw [run_bind, computes, computes' _ x rfl]⟩

theorem pi [Nonempty α] {m : ℕ} {f : X → Fin m → α} (h : ∀ i, ByQueries O T N fun x => f x i) :
    ByQueries O T (m * N) f := by
  induction m with
  | zero => exact (const Fin.elim0).congr fun _ => Subsingleton.elim _ _
  | succ m ih =>
    rw [Nat.succ_mul]
    exact ((ih fun i => h i.succ).bind (g := fun rest x => Matrix.vecCons (f x 0) rest)
      fun x => (h 0).map (Matrix.vecCons · (Fin.tail (f x)))).congr fun x => (Fin.cons_self_tail (f x)).symm

/-- If each query to `O` can be answered by `M` queries to `O'`, then `N` of them can be answered by `N M`. -/
theorem trans [Nonempty α] {O' : X → Q' → R'} {T' : Q' → Prop} (h : ByQueries O T N f)
    (each : ∀ q, T q → ByQueries O' T' M fun x => O x q) : ByQueries O' T' (N * M) f := by
  obtain ⟨A, few, allowed, computes⟩ := h
  refine congr ?_ fun x => (computes x).symm
  clear computes
  induction A generalizing N with
  | ret a => exact const a
  | ask q k ih =>
    obtain _ | N := N
    · exact few.elim
    rw [Nat.succ_mul, add_comm]
    exact (each q allowed.1).bind (g := fun r x => (k r).run (O x)) fun x => ih _ (few _) (allowed.2 _)

/-- The value depends only on the answers to the allowed queries. -/
theorem eq_of_agree (h : ByQueries O T N f) {x y : X} (same : ∀ q, T q → O x q = O y q) : f x = f y := by
  obtain ⟨A, -, allowed, computes⟩ := h
  rw [← computes, ← computes, allowed.run_congr same]

end ByQueries
end WalkingOut.Oracle
