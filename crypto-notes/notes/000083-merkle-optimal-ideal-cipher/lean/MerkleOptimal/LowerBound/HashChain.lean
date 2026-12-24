import Shared.Probability.Part
import MerkleOptimal.Background.Protocols

/-!
# A hash chain needs many batches

Both parties apply a random function `n` times, starting from a public point, and the end of this chain is their secret
(Section 5). One batch takes Eve one link further. To get beyond that, the batch would have to contain the answer to one
of its own queries.
-/

noncomputable section
namespace MerkleOptimal
open Finset Cryptography

/-- An algorithm asks a first batch, which may be empty, and goes on in a way that depends only on its answers. -/
theorem BatchAlg.AtMost.first_batch {Q R α : Type} {A : BatchAlg Q R α} {b n : ℕ} (h : A.AtMost (b + 1) n) :
    ∃ batch : Finset Q, #batch ≤ n ∧ ∀ g : Q → R, ∃ rest : BatchAlg Q R α,
      rest.AtMost b (n - #batch) ∧ ∀ O, (∀ q ∈ batch, O q = g q) → A.run O = rest.run O := by
  cases A with
  | ret a => exact ⟨∅, n.zero_le, fun _ => ⟨.ret a, atMost_ret _ _ _, fun _ _ => rfl⟩⟩
  | ask batch k =>
    exact ⟨batch, h.1, fun g => ⟨k (g ·), h.2 _, fun O same => congrArg (k · |>.run O) (funext fun q => same q q.2)⟩⟩

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-- Suppose that Eve knows the function on the set `S`, where it equals `g`, and that the chain has reached a point `y`
outside it. With `b` more batches she rarely finds the point `b + 1` links further on. Here `total` bounds all that she
will ever know. -/
theorem pr_chain_le {b n total : ℕ} {A : BatchAlg X X X} (few : A.AtMost b n) {S : Finset X} (g : X → X) {y : X}
    (new : y ∉ S) (room : #S + n + b ≤ total) :
    ((unif (X → X)).pr fun H => A.run (S.piecewise g H) = (S.piecewise g H)^[b + 1] y) ≤
      (b * total + 1) / Fintype.card X := by
  induction b generalizing A n S g y with
  | zero =>
    match A, few with
    | .ret a, _ =>
      simpa [BatchAlg.run, new, eq_comm] using
        ((pr_unif_comp (law_apply (K := fun _ => X) y) (· = a)).trans (pr_unif_eq a)).le
  | succ b ih =>
    obtain ⟨batch, small, next⟩ := few.first_batch
    let S' := insert y (S ∪ batch)
    have size : #S' ≤ #S + #batch + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _))
    have lucky : ((unif (X → X)).pr fun G => G y ∈ S') ≤ total / Fintype.card X :=
      ((pr_unif_comp (law_apply (K := fun _ => X) y) (· ∈ S')).trans (pr_unif_mem S')).trans_le (by gcongr; omega)
    -- Draw the function on `S'` first, as `G`.
    rw [← pr_unif_comp (law_piecewise (K := fun _ => X) (· ∈ S')), ← unif_prod_unif, Law.pr_prod']
    refine (Law.ex_le_add_pr _ (c := (b * total + 1) / Fintype.card X) (bad := fun G => G y ∈ S')
      (by positivity) (fun _ => Law.pr_le_one _ _) fun G fresh => ?_).trans
      ((add_le_add le_rfl lucky).trans_eq (by push_cast; ring))
    obtain ⟨rest, fewer, runs⟩ := next (S.piecewise g G)
    refine le_of_eq_of_le (Law.pr_congr _ fun H => ?_) (ih fewer (S.piecewise g G) fresh (by omega))
    have same : (S.piecewise g fun x => if x ∈ S' then G x else H x) = S'.piecewise (S.piecewise g G) H := by
      ext x
      by_cases old : x ∈ S <;> simp [piecewise, S', old]
    rw [same, runs _ fun q asked => piecewise_eq_of_mem _ _ _ (by simp [S', asked]), Function.iterate_succ_apply,
      piecewise_eq_of_mem _ _ _ (mem_insert_self y _), piecewise_eq_of_notMem _ _ _ new]

/-- Both parties run the same algorithm, and send nothing. -/
def silentProtocol {Q R K : Type} (A : QueryAlg Q R K) : OracleProtocol Q R Unit Unit Unit K where
  secretA := .pure ()
  secretB := .pure ()
  messages := 0
  sayA _ _ := .ret ()
  sayB _ _ := .ret ()
  keyA _ _ := A
  keyB _ _ := A

/-- On a large enough domain, an attack with `b` batches rarely finds the end of a chain of length `b + 1`. -/
theorem hash_chain {b q : ℕ} (large : 100 * (b * (q + b) + 1) < Fintype.card X) :
    ¬AllBrokenInBatches (randomOracle X X) (b + 1) (b + 1) (99 / 100) b q := by
  intro broken
  obtain ⟨start⟩ := id ‹Nonempty X›
  obtain ⟨chain, short, computes⟩ := (HasQueries.iterate (HasQueries.query (R := X)) start (b + 1)).mono (mul_one _).le
  let P := silentProtocol chain
  obtain ⟨eve, few, wins⟩ := broken _ _ _ _ P <|
    budget_of_lists fun H _ _ => ⟨_, _, short.length_le H, short.length_le H, List.Subset.refl _, List.Subset.refl _⟩
  have few : (eve []).AtMost b q := by simpa using few []
  have rare := pr_chain_le (total := q + b) few id (notMem_empty start) (by simp)
  have lost : loss P (randomOracle X X) (fun t H => (eve t).run H) =
      1 - (unif (X → X)).pr fun H => (eve []).run H = chain.run H :=
    congrArg₂ _ (sub_eq_self.2 ((error_eq P).trans (Law.pr_eq_zero _ fun _ => not_not.2 rfl))) rfl
  have tiny : (b * (q + b : ℕ) + 1 : ℝ) / Fintype.card X < 1 / 100 := by
    rw [div_lt_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by norm_num), one_mul, mul_comm]
    exact_mod_cast large
  simp only [piecewise_empty] at rare
  simp only [computes] at lost
  linarith

end MerkleOptimal
