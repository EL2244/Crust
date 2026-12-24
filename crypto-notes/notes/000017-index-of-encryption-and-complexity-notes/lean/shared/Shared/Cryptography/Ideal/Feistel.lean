import Shared.Cryptography.Definitions.Feistel
import Shared.Cryptography.Ideal.Permutations

/-!
# The theorems of Luby and Rackoff

With independent random round functions, three Feistel rounds look like a random permutation, and four do so even with
inverse queries. The outer rounds make the inputs of two middle round functions distinct, and those two rounds then produce
any prescribed outputs with the same probability. The H-coefficient technique does the rest.
-/

noncomputable section
namespace Cryptography
open Finset

/-- The union bound over pairs. -/
theorem pr_not_injOn_le {Ω ι V : Type} (μ : Law Ω) (s : Finset ι) (X : Ω → ι → V) {p : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (μ.pr fun ω => X ω i = X ω j) ≤ p) :
    (μ.pr fun ω => ¬Set.InjOn (X ω) s) ≤ s.card.choose 2 * p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s new ih =>
    have old := ih fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have last := μ.pr_exists_mem_le_card_mul s fun i hi =>
      h i (mem_insert_of_mem hi) a (mem_insert_self a s) fun e => new (e ▸ hi)
    refine (μ.pr_le_add fun ω clash => ?_).trans ((add_le_add last old).trans_eq ?_)
    · rw [coe_insert, Set.injOn_insert (by simpa using new)] at clash
      exact or_iff_not_imp_left.2 fun none inj => clash ⟨inj, none⟩
    · rw [card_insert_of_notMem new, Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      ring

variable {G ι : Type} [AddCommGroup G]

@[simp] theorem feistelRound_apply (f : G → G) (x : G × G) : feistelRound f x = (x.2, x.1 + f x.2) := rfl
@[simp] theorem feistelRound_symm_apply (f : G → G) (y : G × G) : (feistelRound f).symm y = (y.2 - f y.1, y.1) := rfl

variable [Fintype G]

/-- The round functions can be drawn one at a time. -/
theorem pr_feistel_succ {r : ℕ} (E : Equiv.Perm (G × G) → Prop) : (law (feistel (G := G) (r := r + 1))).pr E =
    (unif (G → G)).ex fun g => (law (feistel (G := G) (r := r))).pr fun π => E ((feistelRound g).trans π) := by
  rw [law_finCons]
  rfl

theorem law_feistel_zero : law (feistel (G := G) (r := 0)) = Law.pure (Equiv.refl _) := law_const _

/-- After one round, distinct blocks rarely share their new half. -/
theorem pr_round_not_injOn {s : Finset ι} {q : ℕ} (small : s.card ≤ q) {x : ι → G × G} (hx : Set.InjOn x s) :
    ((unif (G → G)).pr fun f => ¬Set.InjOn (fun i => (x i).1 + f (x i).2) s) ≤ q.choose 2 / Fintype.card G := by
  classical
  rw [div_eq_mul_one_div]
  refine (pr_not_injOn_le _ s _ fun i hi j hj ne => ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.choose_le_choose 2 small)) (by positivity))
  by_cases same : (x j).2 = (x i).2
  · exact (Law.pr_eq_zero _ fun f e => ne (hx hi hj (Prod.ext (by simpa [same] using e) same.symm))).trans_le
      (by positivity)
  · rw [unif_fun, Law.pr_pi_update _ (x i).2]
    refine Law.ex_le_const _ fun f => ?_
    simp only [Function.update_self, Function.update_of_ne same, ← eq_sub_iff_add_eq']
    exact (pr_unif_eq _).le

/-- Two rounds send `u i` to `v i` for all `i` as often as a random function does, if their round functions are evaluated at
distinct points. -/
theorem pr_two_rounds {s : Finset ι} {u v : ι → G × G} (hu : Set.InjOn (fun i => (u i).2) s)
    (hv : Set.InjOn (fun i => (v i).1) s) :
    ((unif (G → G)).ex fun f => (unif (G → G)).pr fun g => ∀ i ∈ s, feistelRound g (feistelRound f (u i)) = v i) =
      1 / Fintype.card (G × G) ^ s.card := by
  have split (f g : G → G) i : feistelRound g (feistelRound f (u i)) = v i ↔
      f (u i).2 = (v i).1 - (u i).1 ∧ g (v i).1 = (v i).2 - (u i).2 := by
    simp only [feistelRound_apply, Prod.ext_iff, eq_sub_iff_add_eq']
    exact and_congr_right fun e => by rw [e]
  simp only [split, imp_and, forall_and]
  refine (Law.pr_prod_and (unif (G → G)) (unif (G → G)) (fun f => ∀ i ∈ s, f (u i).2 = (v i).1 - (u i).1)
    fun g => ∀ i ∈ s, g (v i).1 = (v i).2 - (u i).2).trans ?_
  rw [pr_randomOracle_forall_eq s hu, pr_randomOracle_forall_eq s hv, Fintype.card_prod, Nat.cast_mul, mul_pow,
    one_div_mul_one_div]

private theorem mul_le_ex {Ω : Type} (μ : Law Ω) {good : Ω → Prop} {φ : Ω → ℝ} {ε c : ℝ} (nonneg : 0 ≤ c)
    (rare : (μ.pr fun ω => ¬good ω) ≤ ε) (h0 : ∀ ω, 0 ≤ φ ω) (h : ∀ ω, good ω → φ ω = c) : (1 - ε) * c ≤ μ.ex φ := by
  classical
  rw [Law.pr_not] at rare
  refine (mul_le_mul_of_nonneg_right (show 1 - ε ≤ μ.pr good by linarith) nonneg).trans ?_
  rw [Law.pr_eq, ← Law.ex_mul_const]
  exact μ.ex_mono fun ω => by by_cases g : good ω <;> simp [g, h0, h]

/-- The three birthday terms of either theorem, added up. -/
private theorem birthday_terms (q : ℕ) : (q.choose 2 / Fintype.card G + q.choose 2 / Fintype.card G +
    q.choose 2 / Fintype.card (G × G) : ℝ) ≤ 2 * q ^ 2 / Fintype.card G := by
  have pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have last : (q.choose 2 / Fintype.card (G × G) : ℝ) ≤ q.choose 2 / Fintype.card G :=
    div_le_div_of_nonneg_left (by positivity) pos (Nat.cast_le.2 (by rw [Fintype.card_prod]; exact Nat.le_mul_self _))
  refine (add_le_add le_rfl last).trans ?_
  rw [← add_div, ← add_div, Nat.cast_choose_two]
  exact div_le_div_of_nonneg_right (by nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]) pos.le

/-- Three rounds look like a random function. -/
theorem queryIndist_feistel_three_function (q : ℕ) :
    QueryIndist q (q.choose 2 / Fintype.card G + q.choose 2 / Fintype.card G) (law fun f : Fin 3 → G → G => ⇑(feistel f))
      (randomOracle (G × G) (G × G)) := fun D hD => by
  classical
  refine (D.h_coefficient _ _ (fun τ => ¬Set.InjOn (fun e : (G × G) × G × G => e.2.1) τ.toFinset)
    (ε := q.choose 2 / Fintype.card G) (by positivity) fun O _ τ e good => ?_).trans (add_le_add le_rfl ?_)
  · have agrees : Agrees O τ := e ▸ D.agrees_trace O
    rw [pr_agrees_randomOracle agrees]
    change _ ≤ (law (feistel (G := G) (r := 3))).pr fun π => Agrees π τ
    simp only [pr_feistel_succ, law_feistel_zero, Agrees, ← List.mem_toFinset (l := τ)]
    exact mul_le_ex _ (by positivity)
      (pr_round_not_injOn (τ.toFinset_card_le.trans (e ▸ hD.length_trace_le O)) agrees.injOn_fst)
      (fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)
      fun f inj => pr_two_rounds (u := fun e : (G × G) × G × G => feistelRound f e.1) (v := Prod.snd) inj (not_not.1 good)
  · rw [div_eq_mul_one_div]
    refine le_trans (Law.pr_mono _ fun O clash => ?_) (hD.pr_collision_le (h := fun _ y => y.1) (by positivity)
      fun _ v => ((pr_unif_fst (· = v)).trans (pr_unif_eq v)).le)
    by_contra none
    refine clash fun e he e' he' same => (D.agrees_trace O).injOn_fst he he' (not_not.1 fun ne => none ?_)
    obtain ⟨mem, val⟩ := QueryAlg.mem_trace.1 (List.mem_toFinset.1 he)
    obtain ⟨mem', val'⟩ := QueryAlg.mem_trace.1 (List.mem_toFinset.1 he')
    exact ⟨e.1, mem, e'.1, mem', ne, by rwa [val, val']⟩

/-- **Three rounds look like a random permutation.** -/
theorem queryIndist_feistel_three (q : ℕ) : QueryIndist q (2 * q ^ 2 / Fintype.card G)
    (law fun f : Fin 3 → G → G => ⇑(feistel f)) (law fun π : Equiv.Perm (G × G) => ⇑π) :=
  ((queryIndist_feistel_three_function q).trans (queryIndist_switching q)).mono le_rfl (birthday_terms q)

/-- Four rounds extend a partial permutation almost as often as a random function does. -/
theorem pr_feistel_four_extends {T : Finset ((G × G) × G × G)} {q : ℕ} (small : T.card ≤ q) {σ : Equiv.Perm (G × G)}
    (h : ∀ p ∈ T, σ p.1 = p.2) :
    (1 - (q.choose 2 / Fintype.card G + q.choose 2 / Fintype.card G)) * (1 / Fintype.card (G × G) ^ T.card) ≤
      (law (feistel (G := G) (r := 4))).pr fun π => ∀ p ∈ T, π p.1 = p.2 := by
  have first := pr_round_not_injOn small (x := Prod.fst)
    fun p hp p' hp' e => Prod.ext e (by rw [← h p hp, ← h p' hp', e])
  have last := pr_round_not_injOn small (x := fun p => (-p.2.2, p.2.1)) fun p hp p' hp' e => by
    have e : p.2 = p'.2 := Prod.ext (congrArg Prod.snd e) (neg_injective (congrArg Prod.fst e))
    exact Prod.ext (σ.injective (by rw [h p hp, h p' hp', e])) e
  -- Draw the first and the last round before the middle ones.
  have order : ((law (feistel (G := G) (r := 4))).pr fun π => ∀ p ∈ T, π p.1 = p.2) =
      (unif ((G → G) × (G → G))).ex fun o => (unif (G → G)).ex fun f => (unif (G → G)).pr fun g =>
        ∀ p ∈ T, feistelRound g (feistelRound f (feistelRound o.1 p.1)) = (feistelRound o.2).symm p.2 := by
    simp only [pr_feistel_succ, law_feistel_zero, ex_unif_pair, Equiv.eq_symm_apply]
    exact Law.ex_congr _ fun _ => (Law.ex_congr _ fun _ => Law.ex_comm _ _ _).trans (Law.ex_comm _ _ _)
  rw [order]
  refine mul_le_ex _ (good := fun o => Set.InjOn (fun p : (G × G) × G × G => p.1.1 + o.1 p.1.2) T ∧
    Set.InjOn (fun p : (G × G) × G × G => -p.2.2 + o.2 p.2.1) T) (by positivity)
    ((Law.pr_le_add _ fun _ => not_and_or.1).trans (add_le_add ((pr_unif_fst _).trans_le first) ((pr_unif_snd _).trans_le last)))
    (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) fun o inj => pr_two_rounds inj.1 fun p hp p' hp' e => inj.2 hp hp' ?_
  simpa [neg_add_eq_sub] using congrArg Neg.neg e

/-- **Four rounds look like a random permutation, even with inverse queries.** -/
theorem queryIndist_feistel_four (q : ℕ) : QueryIndist q (2 * q ^ 2 / Fintype.card G)
    (law fun f : Fin 4 → G → G => bothWays (feistel f)) (idealPermutation (G × G)) := by
  classical
  refine (QueryIndist.of_agrees (by positivity) fun τ short O hO h => ?_).mono le_rfl (birthday_terms (G := G) q)
  rw [pr_agrees_idealPermutation ⟨O, hO, h⟩]
  obtain ⟨σ, rfl⟩ := mem_support_law.1 hO
  have small := (card_knownPairs_le τ).trans short
  have real := pr_feistel_four_extends small (agrees_bothWays.1 h)
  have switch := switching_ratio (X := G × G) small
  have combine {a b u v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hw : 0 ≤ w) (h : (1 - b) * u ≤ v)
      (h' : (1 - a) * v ≤ w) : (1 - (a + b)) * u ≤ w := by
    rcases le_total a 1 with le | le
    · nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 le), mul_nonneg (mul_nonneg ha hb) hu]
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu).trans hw
  simp only [pr_law, agrees_bothWays] at real ⊢
  exact combine (by positivity) (by positivity) (by positivity) (Law.pr_nonneg _ _) switch real

end Cryptography
