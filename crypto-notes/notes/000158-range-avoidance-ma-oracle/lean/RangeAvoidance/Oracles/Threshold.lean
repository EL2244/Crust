import RangeAvoidance.Oracles.Loops
import Shared.Probability.Concentration.Chebyshev

/-!
# What one Merlin–Arthur question can find out

A question without coins is an NP question. A question with coins can compare the least expected cost of a witness
with a threshold, up to 1: Arthur repeats the experiment and takes the average.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- The first `n` bits of a list, padded with zeros. -/
def ofList (n : ℕ) (l : List F2) : Str n := fun i => l.getD i.val 0

@[simp] theorem ofList_ofFn_append {n : ℕ} (x : Str n) (l : List F2) : ofList n (List.ofFn x ++ l) = x :=
  funext fun i => by simp [ofList, List.getElem?_append_left]

@[simp] theorem ofList_ofFn {n : ℕ} (x : Str n) : ofList n (List.ofFn x) = x := by
  simpa only [List.append_nil] using ofList_ofFn_append x []

theorem ofFn_ofList {n : ℕ} {l : List F2} (len : l.length = n) : List.ofFn (ofList n l) = l :=
  List.ext_getElem (by simp [len]) fun i _ lt => by simp [ofList, lt]

variable {α Ω : Type} {e : α → Tree} {K : Questions Ω} {n m : α → ℕ}

@[ptime] theorem ptime_ofList {l : α → List F2} (hn : PTime e n) (hl : PTime e l) :
    PTime e fun a => ofList (n a) (l a) := by unfold ofList; ptime

/-- A Merlin–Arthur question whose verifier decides `V`. -/
theorem Decides.askable {V : ∀ a, Ω → Str (n a) → Str (m a) → Prop}
    (hV : Decides (ext e fun a => Str (n a) × Str (m a)) K fun p ω => V p.1 ω p.2.1 p.2.2) (hn : PTime e n)
    (hm : PTime e m) : K.merlin.Askable e fun a ω b =>
      if b then ∃ τ, 1 / 3 < (unif (Str (m a))).pr (V a ω τ) else ∀ τ, (unif (Str (m a))).pr (V a ω τ) < 2 / 3 := by
  classical
  refine ⟨n, m, fun a ω τ r => decide (V a ω (ofList _ τ) (ofList _ r)), hn, hm,
    (hV.pull (fun p => ⟨p.1, ofList (n p.1) p.2.1, ofList (m p.1) p.2.2⟩) (by ptree)).mono fun _ _ _ h =>
      Bool.eq_iff_iff.2 (h.trans decide_eq_true_iff.symm), fun a ω b may => ?_⟩
  simpa only [MayAnswer, ofList_ofFn, decide_eq_true_iff] using may

/-- An NP question. -/
theorem Decides.exists (P : ∀ a, Ω → Str (n a) → Prop) (hn : PTime e n)
    (hP : Decides (ext e fun a => Str (n a)) K fun p ω => P p.1 ω p.2) : Decides e K.merlin fun a ω => ∃ τ, P a ω τ := by
  refine (Finds.ask (Decides.askable (m := fun _ => 0) (V := fun a ω τ _ => P a ω τ)
    (hP.pull (fun p : Σ a, Str (n a) × Str 0 => ⟨p.1, p.2.1⟩) (by ptree)) hn (.const 0))).mono fun a ω b may => ?_
  cases b
  · refine ⟨nofun, fun ⟨τ, h⟩ => absurd (may τ) ?_⟩
    rw [Law.pr_eq_one _ fun _ => h]; norm_num
  · obtain ⟨τ, h⟩ := may
    exact ⟨fun _ => ⟨τ, (Law.exists_of_pr_pos _ (lt_trans (by norm_num) h)).choose_spec⟩, fun _ => rfl⟩

/-- The average of `4 M ^ 2 + 1` trials with values in `[0, M]` is likely to be within `1 / 2` of the expectation. -/
theorem pr_average_far {X : Type} [Finite X] [Nonempty X] (f : X → ℕ) {M : ℕ} (le : ∀ x, f x ≤ M) :
    (unif (Fin (4 * M ^ 2 + 1) → X)).pr (fun r => ((4 * M ^ 2 + 1 : ℕ) : ℝ) / 2 ≤
      |∑ k, (f (r k) : ℝ) - (4 * M ^ 2 + 1 : ℕ) * (unif X).ex fun x => (f x : ℝ)|) ≤ 1 / 4 := by
  generalize hT : 4 * M ^ 2 + 1 = T
  have T_eq : (T : ℝ) = 4 * (M : ℝ) ^ 2 + 1 := by rw [← hT]; push_cast; rfl
  have pos : (0 : ℝ) < T := by rw [T_eq]; positivity
  have var : (unif X).variance (fun x => (f x : ℝ)) ≤ ((M : ℝ) - 0) ^ 2 / 4 :=
    Law.variance_le_of_bounded _ _ fun x _ => ⟨Nat.cast_nonneg _, Nat.cast_le.2 (le x)⟩
  have cheb := Law.chebyshev (Law.pi fun _ : Fin T => unif X) (fun r => ∑ k, (f (r k) : ℝ)) (half_pos pos)
  rw [Law.ex_pi_sum _ _ fun _ x => (f x : ℝ), Law.variance_pi_sum _ _ fun _ x => (f x : ℝ)] at cheb
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at cheb
  rw [unif_pi]
  refine cheb.trans ((div_le_iff₀ (by positivity)).2 ?_)
  have : (unif X).variance (fun x => (f x : ℝ)) ≤ T / 16 := by rw [sub_zero] at var; linarith
  nlinarith

/-- One question tells that some witness has expected cost below `t + 1`, or that all have expected cost above `t`. -/
theorem askable_threshold {cost : ∀ a, Ω → Str (n a) → Str (m a) → ℕ} {M t : α → ℕ}
    (hcost : Computes (ext e fun a => Str (n a) × Str (m a)) K fun p ω => cost p.1 ω p.2.1 p.2.2) (hn : PTime e n)
    (hm : PTime e m) (hM : PTime e M) (le : ∀ a ω τ r, cost a ω τ r ≤ M a) (ht : PTime e t) :
    K.merlin.Askable e fun a ω b => if b then ∃ τ, (unif (Str (m a))).ex (fun r => (cost a ω τ r : ℝ)) < t a + 1
      else ∀ τ, t a < (unif (Str (m a))).ex fun r => (cost a ω τ r : ℝ) := by
  let trials (a : α) (r : Str ((4 * M a ^ 2 + 1) * m a)) (k : Fin (4 * M a ^ 2 + 1)) : Str (m a) :=
    fun i => r (finProdFinEquiv (k, i))
  have total : Computes (ext e fun a => Str (n a) × Str ((4 * M a ^ 2 + 1) * m a)) K fun p ω =>
      ∑ k, cost p.1 ω p.2.1 (trials p.1 p.2.2 k) :=
    .sum (M := fun p => M p.1) (by ptime)
      (hcost.pull (fun q : Σ p : Σ a, Str (n a) × Str ((4 * M a ^ 2 + 1) * m a), Fin (4 * M p.1 ^ 2 + 1) =>
        ⟨q.1.1, q.1.2.1, fun i => q.1.2.2 (finProdFinEquiv (q.2, i))⟩) (by ptree)) hM.weaken fun _ _ _ => le ..
  refine K.merlin.pull (Decides.askable (m := fun a => (4 * M a ^ 2 + 1) * m a)
    (V := fun a ω τ r => 2 * ∑ k, cost a ω τ (trials a r k) ≤ (2 * t a + 1) * (4 * M a ^ 2 + 1))
    (total.test (fun p s => 2 * s ≤ (2 * t p.1 + 1) * (4 * M p.1 ^ 2 + 1)) (by ptime)) hn (by ptime)) (fun a => a) .self
    fun a ω b may => ?_
  have uniform : law (trials a) = unif _ := law_bijective <| Function.bijective_iff_has_inverse.2
    ⟨fun r j => r (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2,
      fun r => funext fun j => congrArg r (finProdFinEquiv.apply_symm_apply j),
      fun r => by funext k i; simp only [trials, Equiv.symm_apply_apply]⟩
  have same (τ) := pr_unif_comp uniform fun r => 2 * ∑ k, cost a ω τ (r k) ≤ (2 * t a + 1) * (4 * M a ^ 2 + 1)
  simp only [same] at may
  have far (τ) := pr_average_far (cost a ω τ) (le a ω τ)
  clear same uniform
  generalize 4 * M a ^ 2 + 1 = T at may far
  have real (τ) (r : Fin T → Str (m a)) : 2 * ∑ k, cost a ω τ (r k) ≤ (2 * t a + 1) * T ↔
      2 * ∑ k, (cost a ω τ (r k) : ℝ) ≤ (2 * t a + 1) * T := by rw [← Nat.cast_le (α := ℝ)]; push_cast; rfl
  simp only [real] at may
  have nonneg : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  cases b
  · refine fun τ => lt_of_not_ge fun low => ?_
    have rejects : (unif (Fin T → Str (m a))).pr (fun r => ¬2 * ∑ k, (cost a ω τ (r k) : ℝ) ≤ (2 * t a + 1) * T) ≤ 1 / 4 :=
      (Law.pr_mono _ fun r h => le_trans (by nlinarith) (le_abs_self _)).trans (far τ)
    rw [Law.pr_not] at rejects
    linarith [may τ]
  · obtain ⟨τ, accepts⟩ := may
    refine ⟨τ, lt_of_not_ge fun high => ?_⟩
    have := accepts.trans_le ((Law.pr_mono _ fun r h => le_trans (by nlinarith) (neg_le_abs _)).trans (far τ))
    norm_num at this

end RangeAvoidance
