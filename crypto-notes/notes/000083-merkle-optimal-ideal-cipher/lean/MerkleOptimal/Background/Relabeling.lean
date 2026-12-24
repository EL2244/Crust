import MerkleOptimal.Background.Protocols

/-!
# Two descriptions of one oracle

If each of two oracles can answer every query to the other with one query of its own, then an attack on all protocols
carries over, with the same numbers of queries and batches. This connects the oracles of the statements with the tables
of entries that the proofs use.
-/

noncomputable section
namespace MerkleOptimal
open Cryptography

variable {Q R Q' R' A B M K α : Type}

/-- A way to answer each query to an oracle `Q → R` with one query to an oracle `Q' → R'`. -/
structure Translation (Q R Q' R' : Type) where
  query : Q → Q'
  answer : Q → R' → R

namespace Translation
variable (τ : Translation Q R Q' R') (O : Q' → R')

/-- The oracle that is simulated. -/
def oracle : Q → R := fun q => τ.answer q (O (τ.query q))

/-! ## Algorithms -/

/-- Run an algorithm on the simulated oracle. -/
def alg (A : QueryAlg Q R α) : QueryAlg Q' R' α := A.subst fun q => .ask (τ.query q) fun r => .ret (τ.answer q r)

@[simp] theorem run_alg (A : QueryAlg Q R α) : (τ.alg A).run O = A.run (τ.oracle O) := QueryAlg.run_subst _ _

theorem asked_alg (A : QueryAlg Q R α) : (τ.alg A).asked O = (A.asked (τ.oracle O)).map τ.query :=
  (QueryAlg.asked_subst _ _).trans List.map_eq_flatMap.symm

theorem atMost_alg {A : QueryAlg Q R α} {n : ℕ} (h : A.AtMost n) : (τ.alg A).AtMost n :=
  (h.subst (c := 1) fun _ => by simp).mono (mul_one n).le

open Classical in
/-- The same for an algorithm that works in batches. -/
def batchAlg (τ : Translation Q R Q' R') : BatchAlg Q R α → BatchAlg Q' R' α
  | .ret a => .ret a
  | .ask batch k => .ask (batch.image τ.query) fun answers =>
      τ.batchAlg (k fun q => τ.answer q (answers ⟨τ.query q, Finset.mem_image_of_mem _ q.2⟩))

@[simp] theorem run_batchAlg (A : BatchAlg Q R α) : (τ.batchAlg A).run O = A.run (τ.oracle O) := by
  induction A with
  | ret a => rfl
  | ask batch k ih => exact ih _

theorem atMost_batchAlg {A : BatchAlg Q R α} {b n : ℕ} (h : A.AtMost b n) : (τ.batchAlg A).AtMost b n := by
  classical
  induction A generalizing b n with
  | ret a => exact BatchAlg.atMost_ret a b n
  | ask batch k ih =>
    match b, h with
    | b + 1, h =>
      exact ⟨Finset.card_image_le.trans h.1,
        fun _ => (ih _ (h.2 _)).mono le_rfl (Nat.sub_le_sub_left Finset.card_image_le n)⟩

/-! ## Protocols -/

variable (P : OracleProtocol Q R A B M K) {world : Law (Q' → R')}

/-- Run a protocol on the simulated oracle. -/
def protocol : OracleProtocol Q' R' A B M K :=
  { P with
    sayA := fun a t => τ.alg (P.sayA a t), sayB := fun b t => τ.alg (P.sayB b t)
    keyA := fun a t => τ.alg (P.keyA a t), keyB := fun b t => τ.alg (P.keyB b t) }

theorem withOracle_protocol : (τ.protocol P).withOracle O = P.withOracle (τ.oracle O) := by
  simp [protocol, OracleProtocol.withOracle]

theorem error_protocol : (τ.protocol P).error world = P.error (world.map τ.oracle) := by
  simp [OracleProtocol.error, withOracle_protocol]

theorem loss_protocol (eve : List M → (Q → R) → K) :
    loss (τ.protocol P) world (fun t O => eve t (τ.oracle O)) = loss P (world.map τ.oracle) eve := by
  simp only [loss, error_protocol, withOracle_protocol]
  simp [protocol]

theorem budget_protocol {QA QB : ℕ} (budget : P.Budget (world.map τ.oracle) QA QB) :
    (τ.protocol P).Budget world QA QB := by
  classical
  intro O hO a ha b hb
  have fewer (l : List Q) : (l.map τ.query).toFinset.card ≤ l.toFinset.card :=
    le_of_eq_of_le (congrArg _ (by ext; simp)) (Finset.card_image_le (f := τ.query))
  have asked : (τ.protocol P).askedA O a b = (P.askedA (τ.oracle O) a b).map τ.query ∧
      (τ.protocol P).askedB O a b = (P.askedB (τ.oracle O) a b).map τ.query := by
    simp only [OracleProtocol.askedA, OracleProtocol.askedB, withOracle_protocol]
    simp [protocol, asked_alg, List.map_flatMap, apply_ite (List.map τ.query)]
  rw [asked.1, asked.2]
  exact (budget _ (Law.mem_support_map.2 ⟨O, hO, rfl⟩) a ha b hb).imp (fewer _).trans (fewer _).trans

end Translation

/-- Each answer of the oracle `F s` is determined by one answer of the oracle `G s`. -/
def DeterminedBy {Ω : Type} (F : Ω → Q → R) (G : Ω → Q' → R') : Prop :=
  ∀ q, ∃ q', Function.FactorsThrough (F · q) (G · q')

theorem DeterminedBy.exists_translation {Ω : Type} [Nonempty Ω] {F : Ω → Q → R} {G : Ω → Q' → R'}
    (h : DeterminedBy F G) : ∃ τ : Translation Q R Q' R', ∀ s, τ.oracle (G s) = F s := by
  choose query determines using h
  have (q : Q) : ∃ answer : R' → R, (F · q) = answer ∘ (G · (query q)) :=
    have : Nonempty R := ‹Nonempty Ω›.map (F · q)
    (Function.factorsThrough_iff _).1 (determines q)
  choose answer same using this
  exact ⟨⟨query, answer⟩, fun s => funext fun q => (congrFun (same q) s).symm⟩

/-- The two oracles differ only in the names of their queries and answers: they are functions of one sample, and each
answer of either is determined by one answer of the other. -/
def Relabeling (world : Law (Q → R)) (world' : Law (Q' → R')) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (F : Ω → Q → R) (G : Ω → Q' → R'),
    world = μ.map F ∧ world' = μ.map G ∧ DeterminedBy F G ∧ DeterminedBy G F

namespace Relabeling
variable {world : Law (Q → R)} {world' : Law (Q' → R')} {QA QB : ℕ} {γ b n : ℝ}

/-- The parties move to the second oracle, and an eavesdropper there moves back. -/
theorem transfer (ρ : Relabeling world world') {P : OracleProtocol Q R A B M K} (budget : P.Budget world QA QB) :
    ∃ (P' : OracleProtocol Q' R' A B M K) (back : Translation Q' R' Q R), P'.Budget world' QA QB ∧
      ∀ eve, loss P world (fun t O => eve t (back.oracle O)) = loss P' world' eve := by
  obtain ⟨Ω, μ, F, G, rfl, rfl, first, second⟩ := ρ
  have := μ.nonempty
  obtain ⟨there, hF⟩ := first.exists_translation
  obtain ⟨back, hG⟩ := second.exists_translation
  rw [show μ.map F = (μ.map G).map there.oracle by simp only [Law.map_map, hF]] at budget ⊢
  refine ⟨there.protocol P, back, there.budget_protocol P budget, fun eve => ?_⟩
  refine (there.loss_protocol P _).symm.trans (loss_congr _ fun O possible t => ?_)
  obtain ⟨s, -, rfl⟩ := Law.mem_support_map.1 possible
  rw [hF, hG]

theorem allBroken (ρ : Relabeling world world') (h : AllBroken world' QA QB γ n) : AllBroken world QA QB γ n := by
  intro A B M K P budget
  obtain ⟨P', back, budget', same⟩ := ρ.transfer budget
  obtain ⟨eve, few, wins⟩ := h A B M K P' budget'
  exact ⟨fun t => back.alg (eve t), fun t => back.atMost_alg (few t), by simpa using (same _).trans_le wins⟩

theorem allBrokenInBatches (ρ : Relabeling world world') (h : AllBrokenInBatches world' QA QB γ b n) :
    AllBrokenInBatches world QA QB γ b n := by
  intro A B M K P budget
  obtain ⟨P', back, budget', same⟩ := ρ.transfer budget
  obtain ⟨eve, few, wins⟩ := h A B M K P' budget'
  exact ⟨fun t => back.batchAlg (eve t), fun t => back.atMost_batchAlg (few t), by simpa using (same _).trans_le wins⟩

end Relabeling
end MerkleOptimal
