import OneKey.Game.HCoefficient

/-!
# Writing down a distinguisher

Each of the known attacks makes a number of small observations, and then accepts or not according to what it has seen. This
file turns such a description into a lower bound on the advantage.
-/

namespace OneKey.Known
open Cryptography Equiv Finset

variable {ι X K T α β : Type} [DecidableEq ι]

/-- `f E P` can be found with `b none` queries to `E` and `b (some i)` queries to `P i`. -/
def Learnable (b : Option ι → ℕ) (f : Perm X → (ι → Perm X) → α) : Prop :=
  ∃ D : QueryAlg (Query ι X) X α, (∀ E P, D.run (oracle E P) = f E P) ∧
    ∀ i, D.CostsAtMost (fun q => if q.1 = i then 1 else 0) (b i)

namespace Learnable

variable {b b' : Option ι → ℕ} {f : Perm X → (ι → Perm X) → α}

theorem const (a : α) : Learnable (X := X) b fun _ _ => a := ⟨.ret a, fun _ _ => rfl, fun _ => trivial⟩

theorem cipher (x : X) : Learnable (ι := ι) (fun a => if none = a then 1 else 0) fun E _ => E x :=
  ⟨.query (none, true, x), fun _ _ => rfl, fun _ => QueryAlg.costsAtMost_query.2 le_rfl⟩

theorem primitive (i : ι) (x : X) : Learnable (fun a => if some i = a then 1 else 0) fun _ P => P i x :=
  ⟨.query (some i, true, x), fun _ _ => rfl, fun _ => QueryAlg.costsAtMost_query.2 le_rfl⟩

theorem mono (hf : Learnable b f) (le : ∀ i, b i ≤ b' i) : Learnable b' f :=
  hf.imp fun _ h => ⟨h.1, fun i => (h.2 i).mono (le i)⟩

theorem bind {g : α → Perm X → (ι → Perm X) → β} (hf : Learnable b f) (hg : ∀ a, Learnable b' (g a)) :
    Learnable (fun i => b i + b' i) fun E P => g (f E P) E P := by
  obtain ⟨D, run, cost⟩ := hf
  choose next run' cost' using hg
  exact ⟨D.bind next, fun E P => by rw [QueryAlg.run_bind, run, run'], fun i => (cost i).bind fun a => cost' a i⟩

theorem map (hf : Learnable b f) (g : α → β) : Learnable b fun E P => g (f E P) :=
  hf.bind (b' := fun _ => 0) fun a => const (g a)

theorem pair {g : Perm X → (ι → Perm X) → β} (hf : Learnable b f) (hg : Learnable b' g) :
    Learnable (fun i => b i + b' i) fun E P => (f E P, g E P) := hf.bind fun a => hg.map (Prod.mk a)

theorem list {view : T → Perm X → (ι → Perm X) → α} (h : ∀ j, Learnable b (view j)) :
    ∀ l : List T, Learnable (fun i => l.length * b i) fun E P => l.map fun j => view j E P
  | [] => const []
  | j :: l => (((h j).pair (list h l)).map fun p => p.1 :: p.2).mono fun _ => by
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Encrypting under a chosen key takes one query for each round. -/
theorem encrypt {n : ℕ} (x : Block n) : ∀ {r : ℕ} (k : Fin (r + 1) → Block n) (ρ : Fin r → ι),
    Learnable (fun a => ∑ j, if some (ρ j) = a then 1 else 0) fun _ P => keyAlternating k (fun j => P (ρ j)) x
  | 0, k, _ => const (k 0 + x)
  | r + 1, k, ρ =>
    (((encrypt x (Fin.init k) (Fin.init ρ)).bind (primitive (ρ (Fin.last r)))).map (k (Fin.last _) + ·)).mono fun a =>
      (Fin.sum_univ_castSucc fun j => if some (ρ j) = a then 1 else 0).ge

/-- Learn `f`, and accept by any rule that depends on nothing else. -/
theorem sub_le_Adv [Finite ι] [Finite X] {key : Law K} {cipher : K → (ι → Perm X) → Perm X} {qe qp : ℕ}
    (hf : Learnable (budgets qe qp) f) (accept : Perm X → (ι → Perm X) → Prop)
    (seen : ∀ E P E' P', f E' P' = f E P → accept E P → accept E' P') {ε : ℝ}
    (ideal : ∀ P, ((unif (Perm X)).pr fun E => accept E P) ≤ ε) :
    ((unif (ι → Perm X)).ex fun P => key.pr fun k => accept (cipher k P) P) - ε ≤ Adv key cipher qe qp := by
  classical
  obtain ⟨D, run, cost⟩ := hf.map fun a => decide (∃ E P, a = f E P ∧ accept E P)
  have decides (E P) : D.run (oracle E P) = true ↔ accept E P := by
    rw [run, decide_eq_true_eq]
    exact ⟨fun ⟨E', P', same, h⟩ => seen E' P' E P same h, fun h => ⟨E, P, rfl, h⟩⟩
  refine le_trans (le_trans (sub_le_sub (le_of_eq ?_) (le_trans (le_of_eq ?_) ((unif _).ex_le_const ideal))) (le_abs_self _))
    (advantage_le_Adv (D := D) ⟨cost none, fun i => cost (some i)⟩) <;> simp only [← decides]
  exacts [Law.ex_comm (unif (ι → Perm X)) key _, Law.ex_comm (unif (Perm X)) (unif (ι → Perm X)) _]

end Learnable

/-- The same for the observations `view j` with `j ∈ S`, at `m` queries of each kind apiece. -/
theorem sub_le_Adv [Finite ι] [Finite X] {key : Law K} {cipher : K → (ι → Perm X) → Perm X} {m q : ℕ} (S : Finset T)
    {view : T → Perm X → (ι → Perm X) → α} (cheap : ∀ j, Learnable (fun _ => m) (view j)) (budget : #S * m ≤ q)
    (accept : Perm X → (ι → Perm X) → Prop)
    (seen : ∀ E P E' P', (∀ j ∈ S, view j E' P' = view j E P) → accept E P → accept E' P') {ε : ℝ}
    (ideal : ∀ P, ((unif (Perm X)).pr fun E => accept E P) ≤ ε) :
    ((unif (ι → Perm X)).ex fun P => key.pr fun k => accept (cipher k P) P) - ε ≤ Adv key cipher q q :=
  Learnable.sub_le_Adv ((Learnable.list cheap S.toList).mono fun a => by cases a <;> rwa [length_toList]) accept
    (fun E P E' P' same => seen E P E' P' fun j hj => List.map_inj_left.1 same j (mem_toList.2 hj)) ideal

theorem card_block (n : ℕ) : Fintype.card (Block n) = 2 ^ n := by simp

variable [Fintype X]

/-- In the ideal world, predictions about distinct plaintexts come true only by luck. -/
theorem pr_predictions_le (S : Finset T) {x : T → X} (distinct : Function.Injective x) (y : T → X) :
    ((unif (Perm X)).pr fun E => ∀ j ∈ S, E (x j) = y j) ≤ 1 / (Fintype.card X).descFactorial #S := by
  classical
  by_cases possible : ∃ E : Perm X, ∀ j ∈ S, E (x j) = y j
  · obtain ⟨E, hE⟩ := possible
    exact (pr_perm_forall_mem_eq S distinct.injOn ((E.injective.comp distinct).injOn.congr hE)).le
  · rw [Law.pr_eq_zero _ (not_exists.1 possible)]
    positivity

theorem pr_predictions_le_pow (S : Finset T) {x : T → X} (distinct : Function.Injective x) (y : T → X)
    (pos : 0 < Fintype.card X) (few : 2 * #S ≤ Fintype.card X) :
    ((unif (Perm X)).pr fun E => ∀ j ∈ S, E (x j) = y j) ≤ (2 / Fintype.card X) ^ #S := by
  refine (pr_predictions_le S distinct y).trans ?_
  rw [← one_div_div _ (2 : ℝ), one_div_pow]
  refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ (Nat.cast_le.2 (Nat.pow_sub_le_descFactorial _ _)))
  rw [Nat.cast_pow]
  refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ two_pos).2 ?_) _
  exact_mod_cast (by omega : Fintype.card X ≤ (Fintype.card X + 1 - #S) * 2)

end OneKey.Known
