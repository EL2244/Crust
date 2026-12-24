import TweakableRounds.Statements
import Shared.Probability.Basic

/-!
# A further round never hurts

A distinguisher against `r + 1` rounds gives one against `r` rounds, which draws the last S-box and the users' last layers for itself.
It applies that round to the answers of its cipher oracle. This turns the shorter network into the longer one, and an ideal cipher
into an ideal cipher.
-/

noncomputable section
namespace TweakableRounds
open Cryptography QueryAlg Equiv

variable {X Tw M : Type} {w r q p users : ℕ}

theorem network_snoc (T : Fin (r + 1) → Layer Tw X w) (L : Layer Tw X w) (S : Fin r → Perm X) (π : Perm X) (t : Tw) :
    network (Fin.snoc T L : Fin (r + 2) → Layer Tw X w) (Fin.snoc S π : Fin (r + 1) → Perm X) t =
      L t * blockwise π * network T S t := by
  have first : (Fin.snoc T L : Fin (r + 2) → Layer Tw X w) 0 = T 0 := Fin.snoc_castSucc (α := fun _ => Layer Tw X w) L T 0
  rw [network, inOrder, List.ofFn_succ_last]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, first]
  simp [network, inOrder, mul_assoc]

/-- Answer a query as if the cipher were followed by `last`, and `π` were one more S-box. -/
def addRound (last : Fin users × Tw → Perm M) (π : Perm X) :
    Query users Tw M (r + 1) X → QueryAlg (Query users Tw M r X) (M ⊕ X) (M ⊕ X)
  | .inl (t, true, x) => ask (.inl (t, true, x)) fun answer => ret (answer.map (last t) id)
  | .inl (t, false, y) => query (.inl (t, false, (last t).symm y))
  | .inr (i, lookup) => if old : i.val < r then query (.inr (⟨i, old⟩, lookup)) else ret (.inr (bothWays π lookup))

theorem run_addRound (last E : Fin users × Tw → Perm M) (S : Fin r → Perm X) (π : Perm X) (z : Query users Tw M (r + 1) X) :
    (addRound last π z).run (Sum.map (access E) (access S)) =
      Sum.map (access fun t => last t * E t) (access (Fin.snoc S π : Fin (r + 1) → Perm X)) z := by
  rcases z with ⟨t, _ | _, x⟩ | ⟨i, lookup⟩
  · rfl
  · rfl
  · cases i using Fin.lastCases <;> simp [addRound, access]

theorem Budget.addRound {D : QueryAlg (Query users Tw M (r + 1) X) (M ⊕ X) Bool} (budget : Budget D q p)
    (last : Fin users × Tw → Perm M) (π : Perm X) : Budget (D.subst (addRound last π)) q p := by
  refine ⟨budget.1.subst ?_, fun i => (budget.2 i.castSucc).subst ?_⟩
  all_goals
    rintro (⟨t, forward, x⟩ | ⟨k, lookup⟩)
    · cases forward <;> simp [TweakableRounds.addRound]
    · by_cases old : k.val < r <;> simp [TweakableRounds.addRound, old, Fin.ext_iff]

/-- **A further round never hurts.** -/
theorem further_round : Statements.FurtherRound := by
  intro X Tw _ _ w r q p bound layer secure users D budget
  let last (L : Fin users → Layer Tw X w) (π : Perm X) (t : Fin users × Tw) : Perm (Fin w → X) := L t.1 t.2 * blockwise π
  -- The probability that the new distinguisher accepts, in a world with `r` rounds.
  let accepts (world : Law (Query users Tw (Fin w → X) r X → (Fin w → X) ⊕ X)) : ℝ :=
    ((layer (Fin.last _)).iid (Fin users)).ex fun L => (unif (Perm X)).ex fun π =>
      world.pr ((D.subst (addRound (last L π) π)).run · = true)
  have sboxes : unif (Fin (r + 1) → Perm X) =
      (unif (Fin r → Perm X)).bind fun S => (unif (Perm X)).map (Fin.snoc (α := fun _ => Perm X) S) := by
    rw [unif_fun, unif_fun]
    exact Law.pi_finSnoc _
  have real : (realWorld (Law.pi layer) network users).pr (D.run · = true) =
      accepts (realWorld (Law.pi (Fin.init layer)) network users) := by
    rw [Law.pi_finSnoc layer]
    simp only [accepts, realWorld, sboxes, Law.iid, Law.pi_bind, Law.pi_map, Law.bind_eq, Law.pure_eq, Law.pr_bind, Law.ex_bind,
      Law.ex_map, Law.pr_pure, run_subst, run_addRound, network_snoc]
    rw [Law.ex_comm]
    exact Law.ex_congr _ fun L => (Law.ex_congr _ fun T => Law.ex_comm ..).trans (Law.ex_comm ..)
  have ideal : accepts (idealWorld users) = (idealWorld users).pr (D.run · = true) := by
    refine (Law.ex_congr _ fun L => ?_).trans (Law.ex_const _ _)
    simp only [idealWorld, sboxes, Law.bind_eq, Law.pure_eq, Law.pr_bind, Law.ex_bind, Law.ex_map, Law.pr_pure, run_subst,
      run_addRound]
    refine .trans (Law.ex_congr _ fun π => ?_) ((Law.ex_comm ..).trans (Law.ex_congr _ fun E => Law.ex_comm ..))
    exact .trans (by rfl) (ex_unif_equiv (piCongrRight fun t => Equiv.mulLeft (last L π t)) _)
  rw [QueryAlg.advantage, real, ← ideal]
  exact Law.abs_ex_sub_le_const _ fun L => Law.abs_ex_sub_le_const _ fun π => secure users _ (budget.addRound _ _)

end TweakableRounds
