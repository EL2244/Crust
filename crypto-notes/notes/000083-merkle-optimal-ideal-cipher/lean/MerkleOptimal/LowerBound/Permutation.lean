import Shared.Cryptography.Ideal.Permutations
import MerkleOptimal.LowerBound.Cipher

/-!
# A secure protocol moves from a random oracle to a single permutation

On a large enough domain, neither the parties nor Eve can tell a permutation with forward queries from a random
function.
-/

noncomputable section
namespace MerkleOptimal
open Cryptography

open Classical in
/-- An event that few queries decide, whatever the coins, has nearly the same probability for both oracles. -/
theorem ex_pr_le_add {Q R A B : Type} {μ ν : Law (Q → R)} {q : ℕ} {ε : ℝ} (close : QueryIndist q ε μ ν)
    (α : Law A) (β : Law B) {E : (Q → R) → A → B → Prop} (few : ∀ a b, HasQueries (E · a b) q) :
    (ν.ex fun O => α.ex fun a => β.pr (E O a)) ≤ (μ.ex fun O => α.ex fun a => β.pr (E O a)) + ε := by
  have swap (ρ : Law (Q → R)) :
      (ρ.ex fun O => α.ex fun a => β.pr (E O a)) = α.ex fun a => β.ex fun b => ρ.pr (E · a b) :=
    (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun a => Law.ex_comm _ _ _)
  rw [swap, swap, ← α.ex_const ε, ← Law.ex_add]
  refine α.ex_mono fun a => ?_
  rw [← β.ex_const ε, ← Law.ex_add]
  refine β.ex_mono fun b => ?_
  obtain ⟨D, short, decides⟩ := (few a b).map (decide ·)
  have := (abs_le.1 (close D short)).1
  simp only [decides, decide_eq_true_eq] at this
  linarith

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {QA QB : ℕ} {γ γ' n : ℝ}

/-- A lower bound for a random oracle is a lower bound for one large permutation, with any smaller loss. -/
theorem SomeUnbroken.onePermutation (h : SomeUnbroken (randomOracle X Y) QA QB γ' n) (lt : γ < γ') :
    ∃ (Z : Type) (_ : Finite Z), ¬AllBroken (law fun (π : Equiv.Perm Z) z => π z) QA QB γ n := by
  classical
  obtain ⟨A, B, M, P, budget, -, -, safe⟩ := h
  obtain ⟨y⟩ := id ‹Nonempty Y›
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let q := Fintype.card X + ⌊n⌋₊
  obtain ⟨pad, large⟩ := exists_nat_gt (2 * q.choose 2 / (γ' - γ) : ℝ)
  -- The random oracle is a small part of a random function on `Z`.
  let Z := Y × X × Fin (pad + 1)
  let hash : Translation X Y Z Z := ⟨fun x => (y, x, 0), fun _ z => z.1⟩
  let simulator (σ : Z → Z) : Translation Z Z X Y :=
    ⟨fun z => z.2.1, fun z y' => if z = (y, z.2.1, 0) then (y', (σ z).2) else σ z⟩
  have simulated : randomOracle Z Z = (unif _).bind fun σ => (randomOracle X Y).map (simulator σ).oracle := by
    refine (law_fst_of_bijective (e := fun p : (Z → Z) × (X → Y) => ((simulator p.1).oracle p.2, hash.oracle p.1))
      (Function.Involutive.bijective fun p => ?_)).symm.trans (law_prod _)
    refine Prod.ext (funext fun z => ?_) (funext fun x => by simp [Translation.oracle, simulator, hash])
    by_cases used : z = (y, z.2.1, 0)
    · simp only [Translation.oracle, simulator, hash, ← used, ite_true, Prod.mk.eta]
    · simp only [Translation.oracle, simulator, ite_eq_right used]
  refine ⟨Z, inferInstance, fun broken => safe (Broken.of_simulation (hash := hash) ?_ simulated ?_)⟩
  · exact fun σ H => funext fun x => by simp [Translation.oracle, simulator, hash]
  obtain ⟨eve, few, wins⟩ := broken A B M Bool (hash.protocol P)
    (hash.budget_protocol P fun H _ => budget H (mem_support_unif H))
  refine ⟨eve, few, ?_⟩
  -- A session and the attack on it take at most `q` queries, too few to tell the function from a permutation.
  have table : HasQueries hash.oracle (Fintype.card X) :=
    (HasQueries.pi fun x => (HasQueries.query (hash.query x)).map (hash.answer x)).mono (mul_one _).le
  let t H a b := (P.withOracle H).transcript a b
  have error := ex_pr_le_add (queryIndist_switching (X := Z) q) P.secretA P.secretB fun a b =>
    (table.map fun H => (P.keyA a (t H a b)).run H ≠ (P.keyB b (t H a b)).run H).mono (Nat.le_add_right _ _)
  have success := ex_pr_le_add (queryIndist_switching (X := Z) q) P.secretA P.secretB fun a b =>
    table.bind fun H => (few (t H a b)).hasQueries.map (· = (P.keyB b (t H a b)).run H)
  have small : 2 * (q.choose 2 / Fintype.card Z : ℝ) ≤ γ' - γ := by
    have gap := sub_pos.2 lt
    have size : (pad : ℝ) ≤ Fintype.card Z := mod_cast pad.le_succ.trans <| (Fintype.card_fin _).ge.trans <|
      Fintype.card_le_of_surjective (·.2.2) fun i => ⟨(y, Classical.arbitrary X, i), rfl⟩
    rw [div_lt_iff₀ gap] at large
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    nlinarith
  simp only [loss, OracleProtocol.error, Translation.withOracle_protocol] at wins ⊢
  simp only [Translation.protocol, Translation.run_alg, Protocol.error] at wins ⊢
  simp only [OracleProtocol.withOracle, t] at wins error success ⊢
  linarith

end MerkleOptimal
