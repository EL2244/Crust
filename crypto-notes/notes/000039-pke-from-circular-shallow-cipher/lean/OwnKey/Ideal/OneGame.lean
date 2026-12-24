import OwnKey.Background.Counters
import OwnKey.Ideal.UnionBounds
import Shared.Cryptography.Ideal.RandomOracle
import Shared.Cryptography.Ideal.Simulation

/-! # One game against an ideal cipher

Step 1 of Proposition 10.1. We treat the cipher as a random function E from keys to permutations, and let one query
reveal a whole permutation. Some permutations may be fixed already. The secret key is rarely among those that are fixed
or asked for, and otherwise the answers of counter mode are almost uniform, however the messages depend on the key.

In the shared library, `Close ε μ ν` bounds the statistical distance by ε, `given μ τ` is the distribution of an oracle
given the list τ of queries and answers, and `HasQueries f T` says that `f O` can be computed with T queries to O. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Function

/-! ## A secret entry of a random function -/

section
variable {K R View α : Type} [Fintype K] [Finite R] [Nonempty R] {τ : List (K × R)} {T : ℕ} {δ : ℝ}

/-- An entry that is not fixed can be drawn afresh. -/
private theorem resample_entry [DecidableEq K] (possible : Possible (unif (K → R)) τ) {k : K} (new : k ∉ τ.map Prod.fst)
    (φ : (K → R) → ℝ) :
    (given (unif _) τ).ex φ = (given (unif _) τ).ex fun E => (unif R).ex fun y => φ (update E k y) := by
  obtain ⟨E₀, -, agrees⟩ := possible
  rw [unif_fun, given_pi (by simp) agrees, Law.ex_map, Law.ex_map, Law.ex_pi_update _ k]
  refine Law.ex_congr _ fun E => Law.ex_congr _ fun y => congrArg φ (funext fun x => ?_)
  rcases eq_or_ne x k with rfl | other
  · simp only [ite_eq_right new, update_self]
  · simp only [update_of_ne other]

/-- An algorithm with T queries to a random function E also gets a view that is made from a secret uniform point k and
from `E k`. If the view alone is close to ν, then it can be replaced by an independent sample of ν. -/
theorem secret_entry_is_hidden [Nonempty K] {view : K → R → Law View} {ν : Law View} {A : (K → R) → View → α}
    (possible : Possible (unif (K → R)) τ) (close : ∀ k, Close δ ((unif R).bind (view k)) ν)
    (queries : ∀ v, HasQueries (A · v) T) :
    Close ((τ.length + T) / Fintype.card K + δ)
      ((given (unif _) τ).bind fun E => ((unif K).bind fun k => view k (E k)).map (A E))
      ((given (unif _) τ).bind fun E => ν.map (A E)) := by
  classical
  choose B few runs using queries
  let μ := given (unif (K → R)) τ
  let seen (E : K → R) (v : View) : List K := τ.map Prod.fst ++ (B v).asked E
  refine close_of_pr_le fun event => ?_
  -- Unless k is seen, the entry at k may as well be a fresh one.
  have fixed_secret (k : K) : (μ.ex fun E => (view k (E k)).pr fun v => event (A E v)) ≤
      μ.ex fun E => ((unif R).bind (view k)).pr fun v => event (A E v) ∨ k ∈ seen E v := by
    by_cases old : k ∈ τ.map Prod.fst
    · exact μ.ex_mono fun E => (Law.pr_le_one ..).trans (Law.pr_eq_one _ fun v => .inr (List.mem_append_left _ old)).ge
    rw [resample_entry possible old]
    refine μ.ex_mono fun E => Law.ex_mono (unif R) fun y => ?_
    rw [update_self]
    refine Law.pr_mono _ fun v happens => or_iff_not_imp_right.2 fun unseen => ?_
    have same_run : (B v).run (update E k y) = (B v).run E := QueryAlg.run_congr fun x asked =>
      update_of_ne (ne_of_mem_of_not_mem (List.mem_append_right _ asked) unseen) ..
    simp only [runs] at same_run
    rwa [← same_run]
  -- Now the view is independent of k, so k is rarely seen.
  have rarely_seen (E : K → R) : ((unif K).ex fun k => ν.pr (k ∈ seen E ·)) ≤ (τ.length + T) / Fintype.card K := by
    refine (Law.ex_comm ..).trans_le (ν.ex_le_const fun v => ?_)
    have short : ((seen E v).length : ℝ) ≤ τ.length + T := by simpa [seen] using (few v).length_le E
    calc (unif K).pr (· ∈ seen E v) = (unif K).pr fun k => ∃ x ∈ seen E v, k = x := by simp
      _ ≤ _ := pr_exists_mem_list_le _ fun x => (pr_unif_eq x).le
      _ ≤ _ := by rw [mul_one_div]; gcongr
  calc _ = (unif K).ex fun k => μ.ex fun E => (view k (E k)).pr fun v => event (A E v) := Law.ex_comm μ (unif K) _
    _ ≤ (unif K).ex fun k => μ.ex fun E => (ν.pr fun v => event (A E v)) + ν.pr (k ∈ seen E ·) + δ :=
        Law.ex_mono _ fun k => (fixed_secret k).trans <| μ.ex_mono fun E =>
          ((close k).pr_le _).trans (add_le_add (ν.pr_or_le ..) le_rfl)
    _ ≤ μ.ex fun E => (ν.pr fun v => event (A E v)) + ((τ.length + T) / Fintype.card K + δ) :=
        (Law.ex_comm ..).trans_le <| μ.ex_mono fun E => by
          simp only [Law.ex_add, Law.ex_const]
          linarith [rarely_seen E]
    _ = _ := by rw [Law.ex_add, Law.ex_const]; rfl

end

/-! ## Counter mode -/

variable {ι : Type} [Fintype ι] {m n L T : ℕ} {Q : ι → Query m n}

/-- With a uniform permutation, counter mode gives almost uniform answers. Two of the L counters rarely coincide, and
neither do two of L uniform pads. -/
theorem close_counterMode (few : ∑ i, (Q i).length ≤ L) (w : ∀ i, Fin (Q i).length → Str n) :
    Close (2 * L ^ 2 / 2 ^ n)
      ((unif (Equiv.Perm (Str n))).bind fun π => law fun (r : ι → Str n) i => counterMode π (w i) (r i))
      (unif (Answers Q)) := by
  let Position := Σ i, Fin (Q i).length
  let assemble : (ι → Str n) × (Position → Str n) ≃ Answers Q :=
    { toFun p i := (p.1 i, fun j => p.2 ⟨i, j⟩)
      invFun a := (fun i => (a i).1, fun p => (a p.1).2 p.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  have pads (r : ι → Str n) (distinct : Injective (counters Q r)) :
      Close (L ^ 2 / 2 ^ n) (law fun (π : Equiv.Perm (Str n)) i => counterMode π (w i) (r i))
        (law fun y => assemble (r, y)) := by
    rw [← law_comp (law_add_right fun p : Position => w p.1 p.2) fun y => assemble (r, y)]
    exact (close_permutation_values distinct (by simpa using few)).map fun y => assemble (r, y + fun p => w p.1 p.2)
  have collide : ((unif _).pr fun r => ¬Injective (counters Q r)) ≤ L ^ 2 / 2 ^ n :=
    (pr_counters_collide Q).trans (by gcongr)
  -- On both sides, draw the counters first.
  rw [← law_bijective assemble.bijective, law_prod assemble,
    ← law_prod fun (p : Equiv.Perm (Str n) × (ι → Str n)) i => counterMode p.1 (w i) (p.2 i), law_prod']
  exact (Close.bind_of_bad _ (bad := fun r => ¬Injective (counters Q r)) (by positivity) fun r distinct =>
    pads r (not_not.1 distinct)).mono (by rw [mul_div_assoc]; linarith)

/-- Encryptions under a uniform key k of the messages `w k i`. Both oracles of the game have this form. -/
def keyDependentAnswers (E : Key m n → Equiv.Perm (Str n)) (w : Key m n → ∀ i, Fin (Q i).length → Str n) :
    Law (Answers Q) :=
  (unif _).bind fun k => law fun (r : ι → Str n) i => counterMode (E k) (w k i) (r i)

/-- **One game.** Fix the permutations of the keys in τ. An adversary that has L blocks encrypted and looks at T
permutations cannot tell one choice of key-dependent messages from another. -/
theorem one_game (pos : 0 < m) {τ : List (Key m n × Equiv.Perm (Str n))} (possible : Possible (unif _) τ)
    (few : ∑ i, (Q i).length ≤ L) {D : (Key m n → Equiv.Perm (Str n)) → Answers Q → F2}
    (queries : ∀ a, HasQueries (D · a) T) (w w' : Key m n → ∀ i, Fin (Q i).length → Str n) :
    Close (2 * (τ.length + T + 2 * L ^ 2) / 2 ^ n)
      ((given (unif _) τ).bind fun E => (keyDependentAnswers E w).map (D E))
      ((given (unif _) τ).bind fun E => (keyDependentAnswers E w').map (D E)) := by
  have keys : (2 : ℝ) ^ n ≤ Fintype.card (Key m n) := by simpa using le_self_pow₀ (one_le_pow₀ one_le_two) pos.ne'
  have guess : (τ.length + T : ℝ) / Fintype.card (Key m n) ≤ (τ.length + T) / 2 ^ n := by gcongr
  have uniform (w : Key m n → ∀ i, Fin (Q i).length → Str n) :=
    secret_entry_is_hidden possible (fun k => close_counterMode few (w k)) queries
  refine ((uniform w).trans (uniform w').symm).mono ?_
  rw [mul_div_assoc _ (_ + _), add_div _ (2 * (L : ℝ) ^ 2)]
  linarith

end OwnKey
