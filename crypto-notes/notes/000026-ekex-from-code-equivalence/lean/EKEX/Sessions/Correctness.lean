import EKEX.Sessions.Seeds
import EKEX.Sessions.Settled

/-! # The parties agree on a key

Without a collision of tags the two outputs are equal, and there is a key unless the program stops or all eight batches
fail. -/

noncomputable section
namespace EKEX.Implementation
variable {P : Protocol} (I : Implementation P)

/-- Within one session the coins are exactly uniform, because the two roles differ. -/
theorem randomSession_eq :
    I.randomSession = (law I.play).bind fun s => law fun H => I.derive H s.1 s.2 (List.finRange 8) := by
  refine Law.ext' fun φ => ?_
  let both := Equiv.boolArrowEquivProd Coins
  let ψ (H : Hash) (c : Coins × Coins) : ℝ := φ (I.derive H (I.play c).1 (I.play c).2 (List.finRange 8))
  have each (seeds : Seed × Seed) :
      ((unif Hash).ex fun H => φ (I.session H seeds)) = (unif Hash).ex fun H => (unif (Coins × Coins)).ex (ψ H) := by
    refine (ex_coins id (fun r => bif r then seeds.2 else seeds.1) (fun _ _ e _ => e) fun H c => ψ H (both c)).trans ?_
    refine Law.ex_congr _ fun H => ?_
    simp only [ψ, derive_plant]
    exact ex_unif_equiv both (ψ H)
  rw [randomSession, ex_law, ex_unif_pair, Law.ex_comm]
  simp only [each, Law.ex_const]
  exact Law.ex_comm _ _ ψ

theorem pr_randomSession_le (hW : P.runs ≤ 696) {E : I.Result → Prop} {bad : I.Play → Prop}
    (h : ∀ H s, E (I.settled H s) → bad s) : I.randomSession.pr E ≤ 3 / 2 ^ 221 + (law I.play).pr bad := by
  rw [randomSession_eq, Law.pr_bind]
  refine Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) fun s good => ?_
  rw [pr_law]
  exact (Law.pr_mono _ fun H e => by_contra fun no => good (h H s (I.derive_eq_settled no ▸ e))).trans (I.pr_collides hW s)

theorem pr_inconsistent (hW : P.runs ≤ 696) : (I.randomSession.pr fun R => R.aliceKey ≠ R.bobKey) < 1 / 2 ^ 219 := by
  refine (I.pr_randomSession_le hW (bad := fun _ => False) fun _ _ ne => ne rfl).trans_lt ?_
  rw [Law.pr_false]
  norm_num

/-- The same for many sessions with one hash function. -/
theorem pr_some_inconsistent (hW : P.runs ≤ 696) (n : ℕ) :
    ((unif Hash).ex fun H => (unif (Fin n → Seed × Seed)).pr fun seeds =>
      ∃ j, (I.session H (seeds j)).aliceKey ≠ (I.session H (seeds j)).bobKey) ≤ n * (1 / 2 ^ 219) := by
  have one := (I.pr_inconsistent hW).le
  rw [randomSession, pr_law, pr_unif_prod] at one
  refine le_trans ?_ (mul_le_mul_of_nonneg_left one n.cast_nonneg)
  rw [← Law.ex_const_mul]
  refine Law.ex_mono _ fun H => (Law.pr_exists_le_card_mul_const _ fun j : Fin n =>
    (pr_unif_apply j fun s : Seed × Seed => (I.session H s).aliceKey ≠ (I.session H s).bobKey).le).trans ?_
  rw [Fintype.card_fin]

/-- Here `f` bounds the probability that a batch is not accepted. -/
theorem pr_abort (hW : P.runs ≤ 696) (admissible : I.Admissible) {f : ℝ} (hf : (P.batch.pr fun B => ¬P.Accepts B) ≤ f) :
    (I.randomSession.pr fun R => R.aliceKey = none ∧ R.bobKey = none) < f ^ 8 + 1 / 2 ^ 70 + 1 / 2 ^ 219 := by
  obtain ⟨joint, played, exact, coupled, rare⟩ := admissible.faithful
  have allFail : (joint.pr fun x => ∀ l, ¬P.Accepts (x.2 l)) ≤ f ^ 8 := by
    rw [← Law.pr_map joint Prod.snd fun B => ∀ l, ¬P.Accepts (B l), exact,
      Law.pr_iid_forall _ fun B => ¬P.Accepts B, Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.pr_nonneg _ _) hf 8
  have noWinner : (joint.pr fun x => Fate.winner (fun l => (x.1 l).verdict) (List.finRange 8) = none) ≤
      joint.pr fun x => (∃ l sent, x.1 l = .stopped sent) ∨ ∀ l, ¬P.Accepts (x.2 l) := by
    refine Law.pr_mono_support _ fun x hx none => or_iff_not_imp_left.2 fun going l accepts => ?_
    have same (l : Fin 8) : (x.1 l).verdict = P.verdict (x.2 l) := by
      cases e : x.1 l with
      | stopped sent => exact (going ⟨l, sent, e⟩).elim
      | completed B => rw [coupled x hx l B e]; rfl
    simp only [same] at none
    exact Fate.winner_ne_none (fun l => Protocol.verdict_ne_stopped (x.2 l)) (Protocol.verdict_eq_accepted.2 accepts)
      (List.mem_finRange l) none
  have reduced := I.pr_randomSession_le hW (E := fun R => R.aliceKey = none ∧ R.bobKey = none)
    (bad := fun s => Fate.winner (fun l => (s.1 l).verdict) (List.finRange 8) = none)
    fun _ _ e => Option.map_eq_none_iff.1 e.2
  have coupling := played.pr_le fun s => Fate.winner (fun l => (s.1 l).verdict) (List.finRange 8) = none
  rw [Law.pr_prod'] at coupling
  simp only [Law.ex_const, Law.pr_map joint] at coupling
  linarith [noWinner.trans (Law.pr_or_le _ _ _)]

end EKEX.Implementation
