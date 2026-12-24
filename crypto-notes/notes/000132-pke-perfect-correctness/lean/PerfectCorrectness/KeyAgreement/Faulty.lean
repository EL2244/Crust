import PerfectCorrectness.KeyAgreement.Runs
import Shared.Cryptography.OneWay.FromKeyAgreement
import Shared.Probability.Part

/-!
# What a faulty key agreement provides

Its first key bit is hidden from small circuits, although the transcript nearly determines that bit. So the protocol has at
least one message, and it gives a one-way function (Fact 7.6).
-/

noncomputable section
namespace PerfectCorrectness.KeyAgreement
open Complexity Cryptography Filter Shared Finset

/-! ## An eavesdropper with unbounded time -/

/-- Suppose that the pairs of secrets with a given view form a rectangle, so that the secrets are independent given the view.
Then some function of the view guesses one party's key at least as well as the other party does. -/
theorem exists_guess_of_rectangles {A B V K : Type} [Fintype V] [Fintype K] [Nonempty K] (μ : Law A) (ν : Law B)
    (view : A → B → V) {fitsA : V → A → Prop} {fitsB : V → B → Prop}
    (rectangle : ∀ v a b, view a b = v ↔ fitsA v a ∧ fitsB v b) (f : A → V → K) (g : B → V → K) :
    ∃ guess : V → K, ((μ.prod ν).pr fun s => f s.1 (view s.1 s.2) = g s.2 (view s.1 s.2)) ≤
      (μ.prod ν).pr fun s => guess (view s.1 s.2) = f s.1 (view s.1 s.2) := by
  let weight (v : V) (k : K) : ℝ := μ.pr fun a => fitsA v a ∧ f a v = k
  choose guess likeliest using fun v => Finite.exists_max (weight v)
  refine ⟨guess, (Law.pr_eq_sum_fiber _ _ fun s : A × B => view s.1 s.2).trans_le
    ((sum_le_sum fun v _ => ?_).trans (Law.pr_eq_sum_fiber _ _ fun s : A × B => view s.1 s.2).ge)⟩
  calc _ = ∑ k, weight v k * ν.pr fun b => g b v = k ∧ fitsB v b := by
        refine (Law.pr_eq_sum_fiber _ _ fun s : A × B => g s.2 v).trans (sum_congr rfl fun k _ => ?_)
        refine (Law.pr_congr _ fun s => ?_).trans (Law.pr_prod_and ..)
        have := rectangle v s.1 s.2
        clear likeliest rectangle
        grind
    _ ≤ ∑ k, weight v (guess v) * ν.pr fun b => g b v = k ∧ fitsB v b :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (likeliest v k) (Law.pr_nonneg _ _)
    _ = _ := by
        rw [← mul_sum, ← Law.pr_eq_sum_fiber]
        refine (Law.pr_prod_and ..).symm.trans (Law.pr_congr _ fun s => ?_)
        have := rectangle v s.1 s.2
        clear likeliest rectangle
        grind

/-- With unlimited time, an eavesdropper guesses the last speaker's key at least as often as the other party does. -/
theorem exists_guess {A B M : Type} [Finite M] (P : Protocol A B M F2) :
    ∃ guess : (Fin P.messages → M) → F2, 1 - P.error ≤ (lastSession P).pr fun r => guess r.1 = r.2 := by
  have := Fintype.ofFinite M
  choose fitsA fitsB rectangle using P.exists_view_rectangle
  simp only [error_eq_runs, lastSession_eq_runs, Law.pr_not, sub_sub_cancel, runs, speakerKey, listenerKey,
    ← Protocol.ofFn_view]
  split_ifs
  · exact exists_guess_of_rectangles P.secretA P.secretB P.view rectangle (fun a v => P.keyA a (List.ofFn v))
      fun b v => P.keyB b (List.ofFn v)
  · have swapped := exists_guess_of_rectangles P.secretB P.secretA (fun b a => P.view a b)
      (fun v b a => (rectangle v a b).trans and_comm) (fun b v => P.keyB b (List.ofFn v)) fun a v => P.keyA a (List.ofFn v)
    simp only [Law.pr_prod'] at swapped
    exact swapped

/-! ## Faulty agreement on one bit -/

variable {L : Level} [L.IsStandard] {a b m : ℕ → ℕ}

/-- An efficient protocol for one bit that fails at most a quarter of the time and is secure at the level `L`.
The secret of each party is its string of coins. -/
structure IsFaulty (L : Level) (P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2) : Prop where
  efficient : Protocol.IsEfficient P
  secretA : ∀ n, (P n).secretA = unif _
  secretB : ∀ n, (P n).secretB = unif _
  error : ∀ᶠ n in atTop, (P n).error ≤ 1 / 4
  hidden : L fun n => KeyHidden (P n)

/-- Keep only the first bit of each key. -/
theorem exists_isFaulty {μ : ℕ → ℕ} (h : FaultyKeyAgreementIn μ L) :
    ∃ (a b m : ℕ → ℕ) (P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2),
      IsFaulty L P ∧ ∀ᶠ n in atTop, (P n).messages ≤ μ n := by
  obtain ⟨_, _, m, _, P, efficient, few, error, hidden⟩ := h
  obtain ⟨a, f, ha, hf, secretA⟩ := efficient.secretA
  obtain ⟨b, g, hb, hg, secretB⟩ := efficient.secretB
  have same (n) : runs (seeded (P n) (f n) (g n)) = runs (P n) := runs_seeded_of_law (secretA n) (secretB n)
  refine ⟨a, b, m, fun n => mapKey (seeded (P n) (f n) (g n)) fun key => key 0,
    ⟨isEfficient_mapKey (isEfficient_seeded efficient ha.ptime hb.ptime hf hg) (by efficient), fun _ => rfl, fun _ => rfl,
      error.mono fun n error => (error_mapKey _).trans ?_,
      Level.imp hidden (by monotonic) (.of_forall fun n S ε hidden => KeyHidden.mapKey ?_ (.apply 0) (law_apply 0))⟩, few⟩
  · rwa [error_eq_runs, same, ← error_eq_runs (P n)]
  · rwa [KeyHidden, lastSession_eq_runs, same]

namespace IsFaulty
variable {P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2} (h : IsFaulty L P)
include h

section
omit [L.IsStandard]

/-- Whoever has both secrets can replay the run in polynomial time. -/
theorem efficient_view : Efficient fun n => Function.uncurry (P n).view :=
  h.efficient.efficient_view h.efficient.ptime_messageLength

theorem efficient_speakerKey : Efficient fun n => Function.uncurry (speakerKey (P n)) := by
  have messages := h.efficient.messages.ptime
  unfold speakerKey
  simp only [← Protocol.ofFn_view]
  efficient [h.efficient.keyA.call₂, h.efficient.keyB.call₂, h.efficient_view.call₂]

theorem efficient_listenerKey : Efficient fun n => Function.uncurry (listenerKey (P n)) := by
  have messages := h.efficient.messages.ptime
  unfold listenerKey
  simp only [← Protocol.ofFn_view]
  efficient [h.efficient.keyA.call₂, h.efficient.keyB.call₂, h.efficient_view.call₂]

/-- The real key passes a test that a uniform key is noticeably less likely to pass. -/
theorem exists_test : ∀ᶠ n in atTop, ∃ guess : (Fin (P n).messages → Str (m n)) → F2,
    1 / 4 ≤ ((lastSession (P n)).pr fun r => guess r.1 = r.2) -
      (((lastSession (P n)).map Prod.fst).prod (unif F2)).pr fun r => guess r.1 = r.2 := by
  refine h.error.mono fun n error => (exists_guess (P n)).imp fun guess good => ?_
  have blind (c : F2) : ((unif F2).pr fun x => c = x) = 1 / 2 := by simpa [eq_comm] using pr_unif_eq c
  simp only [Law.pr_prod, blind, Law.ex_const]
  linarith

end

/-- Without messages the test would be a comparison with a constant, which a circuit can make. -/
theorem messages_pos : ∀ᶠ n in atTop, 0 < (P n).messages := by
  filter_upwards [h.exists_test, Level.polynomially h.hidden (by monotonic) 1, eventually_ge_atTop 5]
    with n ⟨guess, noticeable⟩ hidden large
  by_contra! silent
  have constant (v) (x : F2) : guess v = x ↔ x = guess 0 := by
    rw [show v = 0 from funext fun i => absurd i.2 (by omega), eq_comm]
  have small := (Indist.accept hidden IsProj.id.snd.hasCirc (guess 0)).trans
    (one_div_natCast_le (S := 5) (by decide) (by simpa using large))
  simp only [constant] at noticeable
  have := noticeable.trans ((le_abs_self _).trans small)
  norm_num at this

/-- The real and the ideal session are samplable, far apart and indistinguishable. -/
theorem oneWayFunctionExists : OneWayFunctionExists L := by
  have hm := h.efficient.ptime_messageLength
  have messages := h.efficient.messages.ptime
  have real : Samplable fun n => lastSession (P n) := by
    change Samplable fun n => (P n).secretA.bind fun a => (P n).secretB.map fun b => ((P n).view a b, speakerKey (P n) a b)
    efficient [h.efficient.secretA.call, h.efficient.secretB.call, h.efficient_view.call₂, h.efficient_speakerKey.call₂]
  refine .of_far (ν := fun n => ((lastSession (P n)).map Prod.fst).prod (unif F2)) real (by efficient [real.call]) (.const 4)
    (h.exists_test.mono fun n ⟨guess, noticeable⟩ => ⟨by decide, ?_⟩) h.hidden
  exact_mod_cast noticeable.trans ((le_abs_self _).trans (close_statDist _ _ _))

end IsFaulty
end PerfectCorrectness.KeyAgreement
