import SymmetricActions.Protocol.Run
import SymmetricActions.Protocol.Hybrid
import Shared.Complexity.Circuit.Majority
import Shared.Probability.Concentration.Hoeffding

/-! # From a lead over chance to a key (Lemma 8.12, Steps 2 and 3, and Lemma 8.16)

For each of several derivations, Bob draws a key and the parties make many runs. At the end of a run he sends his guess plus
the key. Alice adds her secret and takes the majority. The final key is the sum of the keys of the *active* derivations, those
whose conclusions are false. -/

noncomputable section
namespace SymmetricActions.Cards
open Finset Complexity

variable {J Ω R : Type} [Fintype J] [DecidableEq J] [Finite Ω] [Nonempty Ω] {N : ℕ}

theorem majority_eq {votes : Fin N → F2} {b : F2} (h : N < 2 * #{i | votes i = b}) : majority votes = b := by
  by_contra wrong
  have few := card_le_of_majority_ne wrong
  have all := (card_filter_add_card_filter_not (s := univ) fun i => votes i = b).trans (card_fin N)
  omega

/-- The sum of the keys of the active derivations. -/
def sumOfKeys (active : J → Bool) (keys : J → F2) : F2 := ∑ j, if active j then keys j else 0

omit [DecidableEq J] in
/-- Alice almost surely finds every key. -/
theorem pr_majority_ne (keys : J → F2) {secret guess : Ω → F2} {ε : ℝ} (nonneg : 0 ≤ ε)
    (lead : 1 / 2 + ε ≤ (unif Ω).pr fun o => guess o = secret o) :
    ((unif (J × Fin N → Ω)).pr fun ω => ∃ j, (majority fun i => keys j + guess (ω (j, i)) + secret (ω (j, i))) ≠ keys j) ≤
      Fintype.card J * Real.exp (-(2 * N * ε ^ 2)) := by
  refine Law.pr_exists_le_card_mul_const _ fun j => ?_
  have tail := Law.hoeffding_majority (fun _ : Fin N => unif Ω) (fun _ o => guess o = secret o) (fun _ => lead) nonneg
  rw [← Law.pi_map_comp (fun _ : J × Fin N => unif Ω) (e := Prod.mk j) fun _ _ h => congrArg Prod.snd h, ← unif_pi, Law.pr_map,
    Fintype.card_fin] at tail
  refine le_trans (Law.pr_mono _ fun ω wrong => not_lt.1 fun lt => wrong (majority_eq ?_)) tail
  simpa only [(by decide : ∀ k g s : F2, k + g + s = k ↔ g = s)] using lt

variable (run : J → Ω → R) (guess : Ω → F2)

/-- The transcript and Bob's last bit for every run. In the runs `flipped` he sends the wrong bit. -/
def session (flipped : Finset (J × Fin N)) (keys : J → F2) (ω : J × Fin N → Ω) (t : J × Fin N) : R × F2 :=
  (run t.1 (ω t), keys t.1 + (guess (ω t) + if t ∈ flipped then 1 else 0))

/-- The hybrid session in which the run `t` has the transcript `r` and the guess `σ`. -/
def planted (flipped : Finset (J × Fin N)) (t : J × Fin N) (σ : F2) (r : R) (keys : J → F2) (ω : J × Fin N → Ω) :
    J × Fin N → R × F2 :=
  Function.update (session run guess flipped keys ω) t (r, keys t.1 + σ)

/-- Let `eve w b` be the probability that Eve outputs `b` on the session `w`. If she learns the sum of the keys, then for every
active derivation she predicts Bob's guess in one of its runs. -/
theorem advantage_le {active : J → Bool} {j : J} (hj : active j) {eve : (J × Fin N → R × F2) → F2 → ℝ}
    (total : ∀ w b, eve w (b + 1) = 1 - eve w b) {δ : ℝ}
    (small : ∀ i σ, |(unif Ω).ex fun o => bitSign (guess o) * (unif _).ex fun keys => (unif _).ex fun ω =>
      eve (planted run guess ({j} ×ˢ earlier i) (j, i) σ (run j o) keys ω) (sumOfKeys active keys)| ≤ δ) :
    ((unif _).ex fun keys => (unif _).ex fun ω => eve (session run guess ∅ keys ω) (sumOfKeys active keys)) - 1 / 2 ≤ N * δ := by
  let H (D : Finset (Fin N)) := (unif _).ex fun keys => (unif _).ex fun ω =>
    eve (session run guess ({j} ×ˢ D) keys ω) (sumOfKeys active keys)
  -- Flipping the bit in all the runs of one derivation is the same as flipping its key.
  have ends : H univ = 1 - H ∅ := by
    have key (keys : J → F2) : sumOfKeys active (keys + Pi.single j 1) = sumOfKeys active keys + 1 := by
      rw [sumOfKeys, sum_congr rfl (g := fun k => (if active k then keys k else 0) + if k = j then 1 else 0), sum_add_distrib]
      · simp [sumOfKeys]
      · exact fun k _ => by by_cases h : k = j <;> simp [h, hj]
    have same (keys ω) : session run guess ({j} ×ˢ univ) (keys + Pi.single j 1) ω =
        session run guess ({j} ×ˢ (∅ : Finset (Fin N))) keys ω := funext fun ⟨k, i⟩ => by
      by_cases h : k = j
      · simp [session, h, (by decide : ∀ k g : F2, k + 1 + (g + 1) = k + g)]
      · simp [session, h, Ne.symm h]
    refine (ex_unif_comp (law_add_right (Pi.single j 1 : J → F2)) _).symm.trans ?_
    simp only [H, key, same, total, Law.ex_sub, Law.ex_const]
  have step (i) : |H (insert i (earlier i)) - H (earlier i)| ≤ 2 * δ := by
    let F (σ o) := (unif _).ex fun keys => (unif _).ex fun ω =>
      eve (planted run guess ({j} ×ˢ earlier i) (j, i) σ (run j o) keys ω) (sumOfKeys active keys)
    have resample (D : Finset (Fin N)) (hD : ∀ k, k ≠ i → (k ∈ D ↔ k ∈ earlier i)) :
        H D = (unif Ω).ex fun o => F (guess o + if i ∈ D then 1 else 0) o := by
      refine Eq.trans (Law.ex_congr _ fun keys => ?_) (Law.ex_comm ..)
      rw [unif_pi, Law.ex_pi_update _ (j, i), Law.ex_comm]
      refine Law.ex_congr _ fun o => Law.ex_congr _ fun ω => congrArg (eve · _) (funext fun t => ?_)
      by_cases h : t = (j, i)
      · simp [h, planted, session]
      · have : t ∈ ({j} : Finset J) ×ˢ D ↔ t ∈ ({j} : Finset J) ×ˢ earlier i := by
          simp only [mem_product, mem_singleton]
          exact and_congr_right fun eq => hD _ fun eq' => h (Prod.ext eq eq')
        simp only [planted, session, Function.update_of_ne h, this]
    have signed (o) : F (guess o + 1) o - F (guess o) o = bitSign (guess o) * F 1 o - bitSign (guess o) * F 0 o := by
      obtain h | h := F2.eq_zero_or_one (guess o) <;> simp [h, CharTwo.add_self_eq_zero, neg_add_eq_sub]
    rw [resample _ (by simp +contextual), resample _ fun _ _ => .rfl, ← Law.ex_sub]
    simp only [mem_insert_self, notMem_earlier, ite_true, ite_false, add_zero, signed]
    rw [Law.ex_sub, two_mul]
    exact (abs_sub ..).trans (add_le_add (small i 1) (small i 0))
  have bound := (abs_le.1 (hybrid H step)).1
  rw [ends, Fintype.card_fin] at bound
  have real : H ∅ - 1 / 2 ≤ N * δ := by linarith
  simpa only [H, product_empty] using real

end SymmetricActions.Cards
