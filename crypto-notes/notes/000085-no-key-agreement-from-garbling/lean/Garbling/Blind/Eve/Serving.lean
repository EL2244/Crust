import Garbling.Blind.Eve.Algorithm

/-!
# Serving requests is careful and cheap

A request costs Eve at most `2 n`, apart from the tries of `Reveal` between every two values. If the requests have total
price `b`, then at most `b / Λ` of them are values, and her cost is at most `2 n (b + (b / Λ)²)`. The paper squares the
number of all operations instead. Counting the values separately is what leaves room for our larger parameters.
-/

noncomputable section
namespace Garbling.Blind.Eve
open Cryptography Classical

/-- What is true of Eve's queries `l` when she has served requests of total price `b`. -/
structure Served (σ : Setting) (H : Table) (l : List EveQuery) (b : ℕ) : Prop where
  small : HasSmall σ l
  careful : Careful σ.x H l
  short : ∀ e, .ask (.eval e) ∈ l → (Query.eval e).length ≤ σ.n
  /-- She has asked for at most `b / Λ` evaluations. -/
  evals : σ.Λ * (evaluated l).length ≤ b
  /-- Beyond the small garblings, she has spent at most `2 n (b + (b / Λ)²)`. -/
  cost : σ.Λ ^ 2 * (l.map EveQuery.length).sum ≤
    σ.Λ ^ 2 * ∑ q ∈ smallQueries σ.x, q.length + 2 * σ.n * (σ.Λ ^ 2 * b + b ^ 2)

variable {α : Type} {σ : Setting} {H : Table} {l new : List EveQuery} {b b' : ℕ} {e : GarbledPair}

theorem evaluated_eq_nil (plain : ∀ e, .ask (.eval e) ∉ new) : evaluated new = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun e h => plain e (mem_evaluated.1 h)

theorem cost_reveals {n : ℕ} {es : List GarbledPair} (short : (Query.eval e).length ≤ n)
    (h : ∀ e' ∈ es, (Query.eval e').length ≤ n) :
    ((es.map (EveQuery.reveal e)).map EveQuery.length).sum ≤ 2 * n * es.length := by
  refine (List.sum_le_length_nsmul _ (2 * n) ?_).trans_eq (by simp [mul_comm])
  simp only [List.forall_mem_map]
  exact fun e' mem => (add_le_add short (h e' mem)).trans (two_mul n).ge

namespace Served
variable (h : Served σ H l b)
include h

theorem mono (le : b ≤ b') : Served σ H l b' :=
  ⟨h.small, h.careful, h.short, h.evals.trans le, h.cost.trans (by gcongr)⟩

theorem append (careful : Careful σ.x H (l ++ new)) (short : ∀ e, .ask (.eval e) ∈ new → (Query.eval e).length ≤ σ.n)
    (evals : σ.Λ * (evaluated new).length ≤ b')
    (cost : σ.Λ ^ 2 * (new.map EveQuery.length).sum ≤ 2 * σ.n * (σ.Λ ^ 2 * b' + b * b')) :
    Served σ H (l ++ new) (b + b') := by
  refine ⟨fun z hz => List.mem_append_left _ (h.small z hz), careful,
    fun e mem => (List.mem_append.1 mem).elim (h.short e) (short e), ?_, ?_⟩
  · rw [evaluated_append, List.length_append, Nat.mul_add]; exact Nat.add_le_add h.evals evals
  · rw [List.map_append, List.sum_append, Nat.mul_add]
    exact (Nat.add_le_add h.cost cost).trans (Nat.le.intro (k := 2 * σ.n * (b * b' + b' ^ 2)) (by ring))

/-- A query that is not an evaluation has price 1. -/
theorem single {Q : EveQuery} (plain : ∀ e, .ask (.eval e) ∉ [Q]) (short : Q.length ≤ 2 * σ.n) :
    Served σ H (l ++ [Q]) (b + 1) := by
  refine h.append (h.careful.append plain) (fun e mem => (plain e mem).elim) (by simp [evaluated_eq_nil plain]) ?_
  exact le_trans (by simp) ((Nat.mul_le_mul_left (σ.Λ ^ 2) short).trans (Nat.le.intro (k := 2 * σ.n * b) (by ring)))

variable (pos : 0 < σ.Λ) (free : CollisionFree σ.x H)
include pos free

/-- A value has price `Λ`. -/
theorem value (short : (Query.eval e).length ≤ σ.n) (P : Entries) :
    Served σ H (l ++ (serveValue σ (notesOf σ H l) e P).asked (eveOracle σ.F H)) (b + σ.Λ) := by
  obtain ⟨B, -, asked, cases⟩ := serveValue_cases free h.small e P
  have plain (e' : GarbledPair) : .ask (.eval e') ∉ (evaluated l).map (EveQuery.reveal e) := by simp
  -- Either way, what follows the tries of `Reveal` is careful, evaluates at most `e`, and costs at most `n`.
  obtain ⟨careful, evals, cost⟩ : Careful σ.x H (l ++ (evaluated l).map (.reveal e) ++ B.asked (eveOracle σ.F H)) ∧
      (evaluated (B.asked (eveOracle σ.F H))).Sublist [e] ∧ B.CostsAtMost EveQuery.length σ.n := by
    rcases cases with ⟨z, hz, rfl⟩ | ⟨unknown, rfl⟩
    · have valid : e.ValidFor H z := of_first_eq_some hz
      have : 4 * z.shape.u ≤ σ.n := valid.length_eq.symm.trans_le short
      exact ⟨(h.careful.append plain).append runHerself_plain, by simp [evaluated_eq_nil runHerself_plain],
        runHerself_cost.mono (by omega)⟩
    · refine ⟨(h.careful.append plain).snoc ?_, .refl _, QueryAlg.costsAtMost_query.2 short⟩
      rintro _ ⟨⟩
      simpa [Unknown] using unknown
  rw [asked]
  refine h.append (by simpa only [List.append_assoc] using careful) (fun e' mem => ?_) ?_ ?_
  · rwa [List.mem_singleton.1 (evals.subset (mem_evaluated.2 ((List.mem_append.1 mem).resolve_left (plain e'))))]
  · rw [evaluated_append, evaluated_eq_nil plain]
    exact (Nat.mul_le_mul_left _ evals.length_le).trans_eq (Nat.mul_one _)
  · rw [List.map_append, List.sum_append]
    calc _ ≤ σ.Λ ^ 2 * (2 * σ.n * (evaluated l).length + σ.n) := Nat.mul_le_mul_left _
          (Nat.add_le_add (cost_reveals short fun e' mem => h.short e' (mem_evaluated.1 mem)) (cost.sum_le _))
      _ = σ.n * σ.Λ ^ 2 * 1 + 2 * σ.n * σ.Λ * (σ.Λ * (evaluated l).length) := by ring
      _ ≤ σ.n * σ.Λ ^ 2 * (2 * σ.Λ) + 2 * σ.n * σ.Λ * b :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ h.evals)
      _ = _ := by ring

/-- Each request is served at its price. -/
theorem request (r : Request) :
    Served σ H (l ++ (serve σ (notesOf σ H l) r).asked (eveOracle σ.F H)) (b + r.price σ.Λ) := by
  rcases r with q | ⟨e, P⟩ | ⟨e, e'⟩ <;> rw [serve] <;> split_ifs with short
  any_goals (rw [QueryAlg.asked_ret, List.append_nil]; exact h.mono (Nat.le_add_right _ _))
  · exact h.single (fun e => by simpa using (short.1 e).symm) (by simp only [EveQuery.length]; omega)
  · exact h.value pos free short P
  · exact h.single (by simp) (by simp only [EveQuery.length]; omega)

/-- And so is a whole iteration. -/
theorem iteration {A : QueryAlg Request Answer α} (cheap : A.CostsAtMost (Request.price σ.Λ) b') :
    Served σ H (l ++ (play σ A (notesOf σ H l)).asked (eveOracle σ.F H)) (b + b') := by
  induction A generalizing l b b' with
  | ret a => simpa [play] using h.mono (Nat.le_add_right b b')
  | ask r k ih =>
    simp only [play, QueryAlg.asked_bind, QueryAlg.asked_withTrace, QueryAlg.run_withTrace, trace_eq_notesOf,
      notesOf_append, ← List.append_assoc]
    have := cheap.1
    exact (ih _ (h.request pos free r) (cheap.2 _)).mono (by omega)

end Served
end Garbling.Blind.Eve
