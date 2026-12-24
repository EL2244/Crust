import ThreeXors.AnyPredicate.ToParities.BestCandidateCircuit
import ThreeXors.AnyPredicate.ToParities.WrongCandidatesDiffer

/-! # Selecting the key from a list

For a randomized predicate with non-constant mean, a circuit that outputs a short list containing the key gives a
circuit that finds the key (`pickSt`), provided that both bit values are frequent in the key. Some samples produce the
list, fresh samples score its members, and the best one is selected.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

section
variable {u k n M M' : ℕ} {T L C : Type} [Finite T] [Nonempty T] [Fintype L] [Finite C] [Nonempty C]

/-- If a random list F contains the key, then its best candidate on n fresh samples counts as the key, except with
probability 2^-B for each member of the list. -/
theorem bestCandidate_is_key (P : V k → T → F2) (h : Reads P) (j B : ℕ) (x : Key u)
    (hb : ∀ b, 1 / 2 ^ j ≤ (unif (V u)).pr fun v => x v = b) (hn : 16 * Nat.card T ^ 4 * 2 ^ (u + (j + 1) * k) * B ≤ n)
    (F : C → L → Key u) :
    ((unif C).pr fun c => ∃ l, F c l = x) - Fintype.card L * (1 / 2 ^ B) ≤
      (unif (C × (Fin n → (Hyperedge u k × T) × T × T))).pr fun w =>
      Found P (bestCandidate P (fun r => (w.2 r).2) (view P x fun r => (w.2 r).1, F w.1) univ.toList) x := by
  have hn' : 4 * (Nat.card T : ℝ) ^ 4 * 2 ^ (u + (j + 1) * k) * B ≤ n := by
    have : 4 * Nat.card T ^ 4 * 2 ^ (u + (j + 1) * k) * B ≤ n :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))) hn
    exact_mod_cast this
  -- By a union bound, a wrong candidate rarely scores as well as the key.
  have bad : ((unif (C × (Fin n → (Hyperedge u k × T) × T × T))).pr fun w => ∃ l, ¬Found P (F w.1 l) x ∧
      ptNum (fun r => CountsAgainst P x (F w.1 l) (w.2 r)) ≤ ptNum fun r => CountsAgainst P x x (w.2 r)) ≤
      Fintype.card L * (1 / 2 ^ B) := by
    refine Law.pr_exists_le_card_mul_const _ fun l => ?_
    rw [pr_unif_prod]
    refine Law.ex_le_const _ fun c => ?_
    by_cases f : Found P (F c l) x
    · rw [Law.pr_eq]
      refine Law.ex_le_const _ fun ω => ?_
      rw [ite_eq_right fun q => q.1 f]
      positivity
    · exact (Law.pr_mono _ fun ω q => q.2).trans
        (key_beats_candidate P x (F c l) n B (2 ^ (u + (j + 1) * k)) (by positivity)
          (wrong_candidate_changes_mean P h j x (F c l) hb f) hn')
  -- If the list contains the key, then the best candidate scores at least as well as the key.
  rw [← pr_unif_fst (Ω := C) (Ξ := Fin n → (Hyperedge u k × T) × T × T), sub_le_iff_le_add]
  refine le_trans (Law.pr_mono _ fun w ⟨l, hl⟩ => ?_) ((Law.pr_or_le _ _ _).trans (add_le_add le_rfl bad))
  obtain ⟨l', e⟩ := bestCandidate_mem P (fun r => (w.2 r).2) (view P x fun r => (w.2 r).1, F w.1) ⟨l⟩ univ.toList
  have m := candidateScore_bestCandidate_le P (fun r => (w.2 r).2)
    (view P x fun r => (w.2 r).1, F w.1) l univ.toList (mem_toList.2 (mem_univ l))
  rw [e] at m ⊢
  by_cases f : Found P (F w.1 l') x
  · exact .inl f
  · refine .inr ⟨l', f, ?_⟩
    have m' : candidateScore P (fun r => (w.2 r).2) (view P x fun r => (w.2 r).1) (F w.1 l') ≤
        candidateScore P (fun r => (w.2 r).2) (view P x fun r => (w.2 r).1) (F w.1 l) := m
    rw [hl] at m'
    exact m'

/-- The first M' of the M samples, from which the list is computed. -/
def ptE1 (h : M' + n ≤ M) (i : Fin M') : Fin M := ⟨i.1, by have := i.2; omega⟩

/-- The next n samples, on which the candidates are scored. -/
def ptE2 (h : M' + n ≤ M) (i : Fin n) : Fin M := ⟨M' + i.1, by have := i.2; omega⟩

/-- These two groups of samples are uniform and independent. -/
theorem pt_split (h : M' + n ≤ M) :
    (law fun ω : Fin M → C => ((fun i => ω (ptE1 h i), fun i => ω (ptE2 h i)) : (Fin M' → C) × (Fin n → C))) =
      unif _ := by
  have inj : Function.Injective (Sum.elim (ptE1 h) (ptE2 h)) := by
    rintro (a | a) (b | b) e
    · have : a.1 = b.1 := congrArg (Fin.val (n := M)) e
      exact congrArg _ (Fin.ext this)
    · have : a.1 = M' + b.1 := congrArg Fin.val e
      have := a.2; omega
    · have : M' + a.1 = b.1 := congrArg Fin.val e
      have := b.2; omega
    · have : M' + a.1 = M' + b.1 := congrArg Fin.val e
      exact congrArg _ (Fin.ext (by omega))
  let E : (Fin M' ⊕ Fin n → C) ≃ (Fin M' → C) × (Fin n → C) :=
    ⟨fun z => (fun i => z (.inl i), fun i => z (.inr i)), fun p => Sum.elim p.1 p.2, fun z => funext fun c => by
      rcases c with c | c <;> rfl, fun _ => rfl⟩
  exact (law_comp (law_restrict (Ω := C) inj) E).trans (law_bijective E.bijective)

/-- The circuit that finds the key. It runs the list decoder F on the first M' samples, and returns the candidate that
scores best on the next n, with the coins θ. -/
def selectKey (h : M' + n ≤ M) (P : V k → T → F2) (F : View u k M' → L → Key u) (θ : Fin n → T × T) (vw : View u k M) :
    Key u :=
  bestCandidate P θ ((fun i => vw.1 (ptE2 h i), fun i => vw.2 (ptE2 h i)),
    F (fun i => vw.1 (ptE1 h i), fun i => vw.2 (ptE1 h i))) univ.toList

/-- The probability that this circuit finds the key x, regrouped into the form that `bestCandidate_is_key` bounds. -/
theorem selectKey_success_eq (h : M' + n ≤ M) (P : V k → T → F2) (F : C → View u k M' → L → Key u) (x : Key u) :
    ((unif (C × (Fin n → T × T))).ex fun c => (unif (Fin M → Hyperedge u k × T)).pr fun ω => Found P
       (selectKey h P (F c.1) c.2 (view P x ω)) x) =
    (unif ((C × (Fin M' → Hyperedge u k × T)) × (Fin n → (Hyperedge u k × T) × T × T))).pr fun w =>
      Found P (bestCandidate P (fun r => (w.2 r).2) (view P x fun r => (w.2 r).1, F w.1.1 (view P x w.1.2)) univ.toList)
      x := by
  let E : (C × (Fin n → T × T)) × ((Fin M' → Hyperedge u k × T) × (Fin n → Hyperedge u k × T)) ≃
      (C × (Fin M' → Hyperedge u k × T)) × (Fin n → (Hyperedge u k × T) × T × T) :=
    ⟨fun p => ((p.1.1, p.2.1), fun r => (p.2.2 r, p.1.2 r)),
      fun w => ((w.1.1, fun r => (w.2 r).2), (w.1.2, fun r => (w.2 r).1)), fun _ => rfl, fun _ => rfl⟩
  rw [← law_bijective E.bijective, pr_law, pr_unif_prod]
  refine congrArg _ (funext fun c => ?_)
  rw [← pt_split (C := Hyperedge u k × T) h, pr_law]
  rfl

end

/-- For every choice of its coins, `selectKey` is a small circuit, so it succeeds with probability at most p. On average
it fails only if the key is not good, the list misses the key, or a wrong candidate scores best. -/
theorem pickSt : KeyIsSelectedFromList :=
  ⟨12, fun u k j B n M M' s τ T L _ _ _ P Good δ δ' p hR hG hδ' δ0 hu hk hM hL hs hn ⟨C, _, _, F, hF, hl⟩ fd => by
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
      (unif (Fin M → Hyperedge u k × T)).pr fun ω => Found P (selectKey hs P (F c.1) c.2 (view P x ω)) x) ≤ p :=
    Law.ex_le_const _ fun c => (pt_swap fun ω : (Fin M → Hyperedge u k × T) × Key u =>
      Found P (selectKey hs P (F c.1) c.2 (view P ω.2 ω.1)) ω.2).ge.trans (fd _ (circ c))
  rw [Law.ex_comm] at up
  -- For a good key, it fails with probability at most δ + 2^τ / 2^B.
  have κ0 : (0 : ℝ) ≤ 2 ^ τ / 2 ^ B := by positivity
  have cL : (Fintype.card L : ℝ) * (1 / 2 ^ B) ≤ 2 ^ τ / 2 ^ B := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hL) (by positivity)
  have lo := le_trans
      (Law.ex_mono (φ := fun x => 1 - δ - 2 ^ τ / 2 ^ B - if ¬Good x then (1 : ℝ) else 0) _ fun x => ?_) up
  · rw [Law.ex_sub, Law.ex_const, ← Law.pr_eq] at lo
    linarith
  · by_cases g : Good x
    · rw [ite_eq_right (not_not.2 g), selectKey_success_eq]
      have a := bestCandidate_is_key (C := C × (Fin M' → Hyperedge u k × T)) P hR j B x (hG x g) hn
        fun w => F w.1 (view P x w.2)
      have b := hl x g
      linarith
    · rw [ite_eq_left g]
      exact le_trans (by linarith) (Law.const_le_ex (c := 0) _ fun c => Law.pr_nonneg _ _)⟩

end NoisyPredicate
