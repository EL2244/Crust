import Shared.Cryptography.Ideal.Feistel
import Shared.Cryptography.Ideal.RandomOracle

/-! # Some facts about algorithms that make few queries, and about random permutations -/

noncomputable section

namespace ApproximateObfuscation

open Cryptography Finset

variable {Q R X Y Ω α β : Type} {q q' : ℕ}

/-- Two independent choices can be made in either order. -/
theorem ex_pr_comm (μ : Law α) (ν : Law β) (E : α → β → Prop) :
    (μ.ex fun a => ν.pr (E a)) = ν.ex fun b => μ.pr (E · b) := μ.ex_comm ν _

/-! ## Answering each query with one query to another oracle -/

/-- Run `A`, and answer its query `x` by asking `arg x`. -/
def relay (A : QueryAlg X Y α) (arg : X → Q) (reply : X → R → Y) : QueryAlg Q R α :=
  A.subst fun x => (QueryAlg.query (arg x)).map (reply x)

section
variable {A : QueryAlg X Y α} (arg : X → Q) (reply : X → R → Y) (O : Q → R)

theorem run_relay : (relay A arg reply).run O = A.run fun x => reply x (O (arg x)) := by simp [relay]

theorem asked_relay : (relay A arg reply).asked O = (A.asked fun x => reply x (O (arg x))).map arg := by
  simp [relay, List.map_eq_flatMap]

theorem atMost_relay (h : A.AtMost q) : (relay A arg reply).AtMost q :=
  (h.subst (c := 1) fun _ => (QueryAlg.atMost_query _).map _).mono (Nat.mul_one q).le

end

/-- An algorithm knows what it has asked. -/
theorem hasQueries_run_asked {A : QueryAlg Q R α} (h : A.AtMost q) : HasQueries (fun O => (A.run O, A.asked O)) q :=
  (h.withTrace.hasQueries.map fun p => (p.1, p.2.map Prod.fst)).congr fun _ => by simp

/-! ## Queries to an oracle of a promised form -/

/-- The value `f ω` can be found with `q` queries to the oracle `view ω`. -/
def Determined (view : Ω → Q → R) (f : Ω → α) (q : ℕ) : Prop := ∃ g, HasQueries g q ∧ ∀ ω, g (view ω) = f ω

namespace Determined

variable {view : Ω → Q → R} {f : Ω → α}

theorem ask (view : Ω → Q → R) (x : Q) : Determined view (view · x) 1 := ⟨_, .query x, fun _ => rfl⟩

theorem map (h : Determined view f q) (φ : α → β) : Determined view (fun ω => φ (f ω)) q :=
  let ⟨_, hg, eq⟩ := h
  ⟨_, hg.map φ, fun ω => congrArg φ (eq ω)⟩

theorem bind {f' : α → Ω → β} (h : Determined view f q) (h' : ∀ a, Determined view (f' a) q') :
    Determined view (fun ω => f' (f ω) ω) (q + q') := by
  obtain ⟨g, hg, eq⟩ := h
  choose g' hg' eq' using h'
  exact ⟨_, hg.bind hg', fun ω => by simp only [eq, eq']⟩

theorem pair {f' : Ω → β} (h : Determined view f q) (h' : Determined view f' q') :
    Determined view (fun ω => (f ω, f' ω)) (q + q') := h.bind fun a => h'.map (a, ·)

/-- An algorithm may query an oracle whose answers are themselves found with few queries. -/
theorem comp {O : Ω → X → Y} (h : ∀ x, Determined view (O · x) q') {g : (X → Y) → α} (hg : HasQueries g q) :
    Determined view (fun ω => g (O ω)) (q * q') := by
  choose C hC eq using h
  exact ⟨_, hg.comp (C := fun V x => C x V) hC, fun ω => by simp only [eq]⟩

theorem tuple {k : ℕ} {f : Ω → Fin k → α} (h : ∀ i, Determined view (f · i) 1) : Determined view f k := by
  simpa using comp h (HasQueries.pi HasQueries.query)

end Determined

/-! ## Independent copies of an oracle -/

/-- The copies can be replaced one at a time, even if each query is answered by all of them. -/
theorem queryIndist_copies {μ ν : Law (Q → R)} {ε : ℝ} (h : QueryIndist q ε μ ν) (k : ℕ) :
    QueryIndist q (k * ε) ((μ.iid (Fin k)).map fun O x i => O i x) ((ν.iid (Fin k)).map fun O x i => O i x) := by
  induction k with
  | zero => exact .of_close (.of_eq (Subsingleton.elim _ _) (by simp))
  | succ k ih =>
    have cons (ρ : Law (Q → R)) : ((ρ.iid (Fin (k + 1))).map fun O x i => O i x) =
        ρ.bind fun O => (ρ.iid (Fin k)).bind fun Os => .pure fun x => Fin.cons (O x) (Os · x) := by
      rw [Law.iid, Law.pi_finCons]
      exact ρ.bind_congr fun O => (ρ.iid (Fin k)).map_congr fun Os => funext fun x => funext (Fin.cases rfl fun _ => rfl)
    rw [← Nat.mul_one q] at h ih
    have later := QueryIndist.bind μ fun O => ih.map (C := fun Os x => (Fin.cons (O x) (Os x) : Fin (k + 1) → R))
      fun x => (HasQueries.query x).map _
    have first := QueryIndist.bind (ν.iid (Fin k)) fun Os => h.map (C := fun O x => (Fin.cons (O x) (Os · x) : Fin (k + 1) → R))
      fun x => (HasQueries.query x).map fun r => (Fin.cons r (Os · x) : Fin (k + 1) → R)
    simp only [Law.map, Law.bind_comm (ν.iid (Fin k))] at first
    rw [cons, cons, Nat.cast_succ, add_one_mul]
    exact later.trans first

/-! ## Random permutations -/

variable [Fintype X] [Nonempty X]

/-- Independent random permutations meet consistent constraints at least as often as random functions do. -/
theorem le_pr_permutations {ι κ : Type} [Fintype κ] (S : Finset ι) (which : ι → κ) (x y : ι → X)
    (hx : Set.InjOn (fun j => (which j, x j)) S) (hy : Set.InjOn (fun j => (which j, y j)) S) :
    (1 / Fintype.card X) ^ #S ≤ (unif (κ → Equiv.Perm X)).pr fun π => ∀ j ∈ S, π (which j) (x j) = y j := by
  classical
  have inj {z : ι → X} (h : Set.InjOn (fun j => (which j, z j)) S) (k : κ) : Set.InjOn z (S.filter (which · = k)) := by
    intro i hi j hj eq
    simp only [mem_coe, mem_filter] at hi hj
    exact h hi.1 hj.1 (Prod.ext (hi.2.trans hj.2.symm) eq)
  rw [unif_fun, Law.pr_congr _ (E := fun π : κ → Equiv.Perm X => ∀ j ∈ S, π (which j) (x j) = y j)
    (F := fun π => ∀ k, ∀ j ∈ S.filter (which · = k), π k (x j) = y j)
    fun π => ⟨fun h k j hj => (mem_filter.1 hj).2 ▸ h j (mem_filter.1 hj).1, fun h j hj => h _ j (mem_filter.2 ⟨hj, rfl⟩)⟩,
    Law.pr_pi_forall _ fun k (π : Equiv.Perm X) => ∀ j ∈ S.filter (which · = k), π (x j) = y j,
    card_eq_sum_card_fiberwise (f := which) (t := univ) fun _ _ => mem_univ _, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun k _ => ?_
  have room := card_le_card_of_injOn (t := univ) x (fun _ _ => mem_univ _) (inj hx k)
  rw [pr_perm_forall_mem_eq _ (inj hx k) (inj hy k), one_div_pow]
  exact one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.descFactorial_pos.2 room))
    (by exact_mod_cast Nat.descFactorial_le_pow _ _)

/-- A value of a random permutation that has not been asked for is hard to predict. -/
theorem pr_predicts_permutation_le {A : QueryAlg X X α} (hA : A.AtMost q) (point value : α → X) :
    ((unif (Equiv.Perm X)).pr fun π => point (A.run π) ∉ A.asked π ∧ π (point (A.run π)) = value (A.run π)) ≤
      (1 + (q + 1) ^ 2) / Fintype.card X := by
  classical
  let predicts (O : X → X) : Prop := point (A.run O) ∉ A.asked O ∧ O (point (A.run O)) = value (A.run O)
  have few : HasQueries predicts (q + 1) := (hasQueries_run_asked hA).bind fun p =>
    (HasQueries.query (point p.1)).map fun y => point p.1 ∉ p.2 ∧ y = value p.1
  have function : (randomOracle X X).pr predicts ≤ 1 / Fintype.card X := by
    have fresh := A.ex_resample fun a τ O => if point a ∉ τ.map Prod.fst ∧ O (point a) = value a then 1 else 0
    simp only [QueryAlg.map_fst_trace, ← Law.pr_eq] at fresh
    refine fresh.trans_le (Law.ex_le_const _ fun O => ?_)
    rw [← pr_unif_eq (value (A.run O)), ← Law.pr_pi_apply (fun _ : X => unif X) (point (A.run O)), ← unif_pi]
    exact Law.pr_mono _ fun _ h => by simpa [h.1] using h.2
  refine (((queryIndist_switching (q + 1)).close few).symm.pr_le id).trans ?_
  rw [add_div]
  exact add_le_add function (div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ 2) (Nat.cast_nonneg _))

end ApproximateObfuscation
