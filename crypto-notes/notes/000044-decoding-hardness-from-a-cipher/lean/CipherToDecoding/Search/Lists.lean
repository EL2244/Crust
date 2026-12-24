import CipherToDecoding.Search.Unique
import CipherToDecoding.Cipher.Circuits
import Shared.Complexity.Circuit.Select
import Shared.LinearAlgebra.Growth
import Shared.Probability.Part

/-!
# From a list of candidates to the key

By Lemma 9.1, testing the candidates on `n / 4` pairs leaves only the true key. The pairs need not be fresh.
-/

namespace CipherToDecoding.Search
open Complexity Cryptography

variable {E : Cipher} {c q S : ℕ} {ι : Type} [Fintype ι]

/-- The cost of testing one candidate. -/
def checkSize (c n : ℕ) : ℕ := n / 4 * circuitSize c n + 2 * (n / 4 * n) + 3 * n

theorem polyBounded_checkSize (c : ℕ) : Shared.PolyBounded fun n => checkSize c n := by
  unfold checkSize circuitSize
  fun_prop

/-- One circuit outputs a candidate that is consistent with the first `n / 4` pairs. -/
theorem exists_pick (bounded : E.Bounded c) (enough : E.n / 4 ≤ q) {A : ι → E.View q → Block E.n}
    (circ : ∀ r, HasCirc (A r) S) : ∃ F : E.View q → Block E.n, HasCirc F (Fintype.card ι * (2 * S + checkSize c E.n)) ∧
      ∀ ω P, (∃ r, A r (view ω P) = ω.1) → F (view ω P) = ω.1 ∨ Ambiguous ω fun i => P (Fin.castLE enough i) := by
  classical
  let e := Fintype.equivFin ι
  let consistent (r : Fin (Fintype.card ι)) (v : E.View q) : Prop :=
    (fun i => E.encryptOn (A (e.symm r) v) v.1 (v.2 (Fin.castLE enough i)).1) = fun i => (v.2 (Fin.castLE enough i)).2
  have test (r) : HasCirc (fun v => if consistent r v then (1 : F2) else 0) _ :=
    ((circ (e.symm r)).share (.pi_const (f := fun (z : E.View q × Block E.n) (i : Fin (E.n / 4)) =>
      E.encryptOn z.2 z.1.1 (z.1.2 (Fin.castLE enough i)).1) fun i => bounded.hasCirc_encryptOn.comp_proj
        (f := fun z : E.View q × Block E.n => (z.2, z.1.1, (z.1.2 (Fin.castLE enough i)).1)) (by fun_prop))).eqTest
      (IsProj.hasCirc (s := 0) (f := fun (v : E.View q) i => (v.2 (Fin.castLE enough i)).2) (by fun_prop))
  obtain ⟨F, size, first⟩ := exists_hasCirc_first test fun r => circ (e.symm r)
  refine ⟨F, size.mono (Nat.mul_le_mul_left _ ?_), fun ω P ⟨r, hr⟩ => ?_⟩
  · simp only [checkSize, len_fun, len_F2, Fintype.card_fin, ZMod.card, mul_one]
    omega
  obtain ⟨r, least⟩ := exists_minimal_of_wellFoundedLT (consistent · (view ω P))
    ⟨e r, funext fun i => by rw [e.symm_apply_apply, hr]; exact E.encryptOn_entries ω _⟩
  have hr : consistent r (view ω P) := least.prop
  rw [first _ r (ite_eq_left hr) fun l hl => by rw [ite_eq_right (least.not_prop_of_lt hl)]; decide]
  exact or_iff_not_imp_left.2 fun ne => ⟨_, ne, fun i => (E.encryptOn_entries (_, ω.2) _).symm.trans (congrFun hr i)⟩

/-- If the key is hard to find, then a short list is hardly more likely to contain it. -/
theorem pr_list_le (𝓛 : E.Ensemble) (bounded : E.Bounded c) {Q B : ℕ} {p : ℝ}
    (hard : Unpredictable (E.keyRecovery 𝓛.matrices Q) B p) (enough : E.n / 4 ≤ Q) (pairs : q ≤ Q)
    {A : ι → E.View q → Block E.n} (circ : ∀ r, HasCirc (A r) S)
    (size : Fintype.card ι * (2 * S + checkSize c E.n) ≤ B) :
    ((E.keyRecovery 𝓛.matrices q).pr fun x => ∃ r, A r x.1 = x.2) ≤ p + ambiguity E.n := by
  obtain ⟨F, hF, picks⟩ := exists_pick bounded enough fun r => (circ r).comp_proj
    (f := fun v : E.View Q => (v.1, fun i => v.2 (Fin.castLE pairs i))) (by fun_prop)
  have fewer {m : ℕ} (le : m ≤ Q) :=
    pr_select_plaintexts 𝓛.instances (law_restrict (Ω := Block E.n) (Fin.castLE_injective le))
  have found := hard F (hF.mono size)
  have ambiguous := pr_ambiguous_le 𝓛
  rw [keyRecovery_eq, Law.pr_map] at found ⊢
  rw [← fewer enough] at ambiguous
  rw [← fewer pairs]
  refine le_trans (Law.pr_le_add _ fun x => ?_) (add_le_add found ambiguous)
  exact picks x.1 x.2

end CipherToDecoding.Search
