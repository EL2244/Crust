import ThreeXors.AnyPredicate.DistinctPositions.ScoreOfCandidate
import ThreeXors.AnyPredicate.ToParities.SelectingTheKey

/-! # Selecting the key from a list, with distinct positions

A circuit that outputs a list containing the key gives a circuit that finds the key, or its complement when the
predicate cannot tell the two apart (`key_is_selected_distinct`). The circuit is `selectKey` again. It scores all
candidates on fresh samples and keeps the best.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

section
variable {u k n M M' : ℕ} {T L C : Type} [Finite T] [Nonempty T] [Fintype L] [Finite C] [Nonempty C]
    [Nonempty (DistinctTuple u k)]

/-- If a random list F contains the key, then its best candidate on n fresh samples counts as the key, except with
probability 2^-B for each member of the list. -/
theorem bestCandidate_is_key_distinct (P : V k → T → F2) (h : Reads P) (j B : ℕ) (hu : (j + 3) * k + 1 ≤ u) (x : Key u)
    (hb : ∀ b, 1 / 2 ^ j ≤ (unif (V u)).pr fun v => x v = b) (hn : 16 * Nat.card T ^ 4 * 2 ^ (u + (j + 1) * k) * B ≤ n)
    (F : C → L → Key u) :
    ((unif C).pr fun c => ∃ l, F c l = x) - Fintype.card L * (1 / 2 ^ B) ≤
      (unif (C × (Fin n → (DistinctTuple u k × T) × T × T))).pr fun w =>
      Found P (bestCandidate P (fun r => (w.2 r).2) (distinctView P x fun r => (w.2 r).1, F w.1) univ.toList) x := by
  have hn' : 4 * (Nat.card T : ℝ) ^ 4 * 2 ^ (u + (j + 1) * k + 1) * B ≤ n := by
    have : 4 * Nat.card T ^ 4 * 2 ^ (u + (j + 1) * k + 1) * B ≤ n := by
      refine le_trans (Nat.mul_le_mul_right _ ?_) hn
      rw [pow_succ 2]
      generalize 2 ^ (u + (j + 1) * k) = q
      generalize Nat.card T ^ 4 = p
      exact le_trans (Nat.le_add_right _ (8 * p * q)) (le_of_eq (by ring))
    exact_mod_cast this
  -- By a union bound, a wrong candidate rarely scores as well as the key.
  have bad : ((unif (C × (Fin n → (DistinctTuple u k × T) × T × T))).pr fun w => ∃ l, ¬Found P (F w.1 l) x ∧
      ptNum (fun r => CountsAgainstVia Subtype.val P x (F w.1 l) (w.2 r)) ≤
          ptNum fun r => CountsAgainstVia Subtype.val P x x (w.2 r)) ≤ Fintype.card L * (1 / 2 ^ B) := by
    refine Law.pr_exists_le_card_mul_const _ fun l => ?_
    rw [pr_unif_prod]
    refine Law.ex_le_const _ fun c => ?_
    by_cases f : Found P (F c l) x
    · rw [Law.pr_eq]
      refine Law.ex_le_const _ fun ω => ?_
      rw [ite_eq_right fun q => q.1 f]
      positivity
    · exact (Law.pr_mono _ fun ω q => q.2).trans
        (key_beats_candidate_via Subtype.val P x (F c l) n B (2 ^ (u + (j + 1) * k + 1)) (by positivity)
           (wrong_candidate_changes_mean_distinct P h j hu x (F c l) hb f) hn')
  -- If the list contains the key, then the best candidate scores at least as well as the key.
  rw [← pr_unif_fst (Ω := C) (Ξ := Fin n → (DistinctTuple u k × T) × T × T), sub_le_iff_le_add]
  refine le_trans (Law.pr_mono _ fun w ⟨l, hl⟩ => ?_) ((Law.pr_or_le _ _ _).trans (add_le_add le_rfl bad))
  obtain ⟨l', e⟩ :=
    bestCandidate_mem P (fun r => (w.2 r).2) (distinctView P x fun r => (w.2 r).1, F w.1) ⟨l⟩ univ.toList
  have m := candidateScore_bestCandidate_le P (fun r => (w.2 r).2)
    (distinctView P x fun r => (w.2 r).1, F w.1) l univ.toList (mem_toList.2 (mem_univ l))
  rw [e] at m ⊢
  by_cases f : Found P (F w.1 l') x
  · exact .inl f
  · refine .inr ⟨l', f, ?_⟩
    have m' : candidateScore P (fun r => (w.2 r).2) (distinctView P x fun r => (w.2 r).1) (F w.1 l') ≤
        candidateScore P (fun r => (w.2 r).2) (distinctView P x fun r => (w.2 r).1) (F w.1 l) := m
    rw [hl] at m'
    exact m'

/-- The probability that `selectKey` finds the key x, regrouped into the form that `bestCandidate_is_key_distinct`
bounds. -/
theorem selectKey_success_eq_distinct (h : M' + n ≤ M) (P : V k → T → F2) (F : C → View u k M' → L → Key u)
    (x : Key u) :
    ((unif (C × (Fin n → T × T))).ex fun c =>
       (unif (Fin M → DistinctTuple u k × T)).pr fun ω => Found P (selectKey h P (F c.1) c.2 (distinctView P x ω)) x) =
    (unif ((C × (Fin M' → DistinctTuple u k × T)) × (Fin n → (DistinctTuple u k × T) × T × T))).pr fun w =>
      Found P (bestCandidate P (fun r => (w.2 r).2)
        (distinctView P x fun r => (w.2 r).1, F w.1.1 (distinctView P x w.1.2)) univ.toList) x := by
  let E : (C × (Fin n → T × T)) × ((Fin M' → DistinctTuple u k × T) × (Fin n → DistinctTuple u k × T)) ≃
      (C × (Fin M' → DistinctTuple u k × T)) × (Fin n → (DistinctTuple u k × T) × T × T) :=
    ⟨fun p => ((p.1.1, p.2.1), fun r => (p.2.2 r, p.1.2 r)),
      fun w => ((w.1.1, fun r => (w.2 r).2), (w.1.2, fun r => (w.2 r).1)), fun _ => rfl, fun _ => rfl⟩
  rw [← law_bijective E.bijective, pr_law, pr_unif_prod]
  refine congrArg _ (funext fun c => ?_)
  rw [← pt_split (C := DistinctTuple u k × T) h, pr_law]
  rfl

end

/-- For every choice of its coins, `selectKey` is a small circuit, so it succeeds with probability at most p. On average
it fails only if the list decoder fails or a wrong candidate scores best. -/
theorem key_is_selected_distinct : KeyIsSelectedDistinct :=
  ⟨12, fun u k j B n M M' s τ _ T L _ _ _ P δ p hR hj hu hk hM hL hs hn ⟨C, _, _, F, hF, hl⟩ fd => by
  -- The circuit is the list decoder, followed by one comparison for each candidate.
  have circ (c : C × (Fin n → T × T)) : HasCirc (selectKey hs P (F c.1) c.2) (s + 2 ^ (12 * τ + 12)) := by
    have a := (hF c.1).comp_proj
        (f := fun vw : View u k M => ((fun i => vw.1 (ptE1 hs i), fun i => vw.2 (ptE1 hs i)) : View u k M'))
        (by fun_prop)
    have b : HasCirc (fun vw : View u k M => ((fun i => vw.1 (ptE2 hs i), fun i => vw.2 (ptE2 hs i)) : View u k n)) 0 :=
      IsProj.hasCirc (by fun_prop)
    have r := (hasCirc_bestCandidate (L := L) hu hk (show n ≤ 2 ^ τ by omega) P c.2 univ.toList).comp (b.prodMk a)
    rw [length_toList, card_univ] at r
    have z := raise_exponent (12 * τ + 12) (mul_le_two_pow_add hL (le_refl (2 ^ (4 * τ + 12))))
    exact (r.mono (by omega)).congr fun _ => rfl
  -- So it succeeds with probability at most p, also on average over its coins.
  have up : ((unif (C × (Fin n → T × T))).ex fun c => (unif (Key u)).ex fun x =>
      (unif (Fin M → DistinctTuple u k × T)).pr fun ω =>
        Found P (selectKey hs P (F c.1) c.2 (distinctView P x ω)) x) ≤ p :=
    Law.ex_le_const _ fun c => (pt_swap fun ω : (Fin M → DistinctTuple u k × T) × Key u =>
      Found P (selectKey hs P (F c.1) c.2 (distinctView P ω.2 ω.1)) ω.2).ge.trans (fd _ (circ c))
  rw [Law.ex_comm] at up
  -- For each key, it succeeds almost as often as the list decoder, up to 2^τ / 2^B.
  have κ0 : (0 : ℝ) ≤ 2 ^ τ / 2 ^ B := by positivity
  have cL : (Fintype.card L : ℝ) * (1 / 2 ^ B) ≤ 2 ^ τ / 2 ^ B := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hL) (by positivity)
  rw [pr_unif_prod] at hl
  have lo := le_trans (Law.ex_mono (φ := fun x => ((unif (C × (Fin M' → DistinctTuple u k × T))).pr fun w =>
    (∀ b, 1 / 2 ^ j ≤ (unif (V u)).pr fun v => x v = b) ∧ ∃ l, F w.1 (distinctView P x w.2) l = x) - 2 ^ τ / 2 ^ B) _
      fun x => ?_) up
  · rw [Law.ex_sub, Law.ex_const] at lo
    exact (show ∀ a : ℝ, 1 - δ ≤ a → a - 2 ^ τ / 2 ^ B ≤ p → 1 - (δ + 2 ^ τ / 2 ^ B) ≤ p from fun a h h' => by linarith)
      _ hl lo
  · rw [pr_const_and_eq_mul]
    by_cases g : ∀ b, 1 / 2 ^ j ≤ (unif (V u)).pr fun v => x v = b
    · rw [ite_eq_left g, mul_one, selectKey_success_eq_distinct]
      have a := bestCandidate_is_key_distinct (C := C × (Fin M' → DistinctTuple u k × T)) P hR j B hj x g hn
        fun w => F w.1 (distinctView P x w.2)
      linarith
    · rw [ite_eq_right g, mul_zero]
      exact le_trans (by linarith) (Law.const_le_ex (c := 0) _ fun c => Law.pr_nonneg _ _)⟩

end DistinctPositions
