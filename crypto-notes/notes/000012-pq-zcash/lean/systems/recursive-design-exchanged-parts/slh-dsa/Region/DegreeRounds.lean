import Region.NarrowFrontDefs
/-! Rounds of degree a: a false claim stays false. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP
variable {K Msg Cell ι : Type} [Field K] [Fintype K] [CharP K 2] {a : ℕ} {F : (ι → K) → K}
/-- degree a along lines -/
def Fd (a : ℕ) (F : (ι → K) → K) : Prop := ∀ f : ι → K → K, (∀ m, Deg 1 (f m)) → Deg a fun y => F (f · y)
theorem ea_one (hF : Fd a F) (r k c : K) (s : List K) (t : ι → ℕ → K) (m : ℕ → K) : let H := fun y => c + ∑ i ∈ range a, (y ^ (i + 1) + r) * m i - (k + mle s fun X => F fun j => fold y (t j) X)
    Deg a H ∧ (H 0 = 0 → H 1 = 0 → c = k + mle (r :: s) fun X => F (t · X)) := by
  refine ⟨((Deg.const _).add (Deg.sum _ fun i u => (((Deg.pow _).le (mem_range.1 u)).add (Deg.const _)).mulc _)).sub ((Deg.const _).add (mle_deg s fun X => hF _ fun _ => fold_deg _ _)), fun e0 e1 => ?_⟩
  simp only [fold_zero, fold_one, zero_pow (Nat.succ_ne_zero _), one_pow, ← mul_sum] at e0 e1
  rw [show ∀ G : ℕ → K, mle (r :: s) G = mle s fun X => (1 - r) * G (2 * X) + r * G (2 * X + 1) from fun G => congrArg (mle s) (funext fun X => by simp only [TowerProofs.fold]; ring), mle_lin]
  linear_combination (1 - r) * e0 + r * e1 - r * (∑ i ∈ range a, m i) * two0 (K := K)
variable (dE : Msg → ℕ → K) {ch : Cell → Option K} [Fintype Cell] {ε : ℝ}
variable (d : Draw ε ((a + 3 : ℕ) / Fintype.card K) ch)
include d
theorem ea_nz (n : ℕ) : ∀ (r : List K) (f : ℕ → K) c, (∃ i < 2 ^ r.length * n, f i ≠ 0) → Safe ε (fun o => o.1.length = r.length ∧ ∃ i < n, folds o.1 f i ≠ 0) (ea dE ch a r c)
  | [], _, _, i => ⟨rfl, by simpa using i⟩
  | _ :: r, f, c, i => fun _ => safe_chal d _ ((fold_nz (N := 2 ^ r.length * n) (by rwa [List.length_cons, pow_succ', mul_assoc] at i)).trans (by gcongr; exact_mod_cast (by omega : 1 ≤ a + 3))) fun _ z =>
      (ea_nz n r _ _ (not_not.1 z)).bind fun _ x => ⟨congrArg (· + 1) x.1, x.2⟩
variable (hF : Fd a F) (s : List K)
include hF
omit d in
theorem ea_pr {r k c : K} {t : ι → ℕ → K} (m : ℕ → K) (n : c ≠ k + mle (r :: s) fun X => F (t · X)) : (pr fun y => c + ∑ i ∈ range a, (y ^ (i + 1) + r) * m i = k + mle s fun X => F fun j => fold y (t j) X) ≤ (a + 3 : ℕ) / Fintype.card K :=
  have h := ea_one hF r k c s t m; (pr_mono fun _ => sub_eq_zero.2).trans ((h.1.pr (Deg.const 0) fun e => n (h.2 (congrFun e 0) (congrFun e 1))).trans (by gcongr; omega))
theorem ea_safe (k : K) : ∀ (r : List K) (t : ι → ℕ → K) c, c ≠ k + mle (r ++ s) (fun X => F (t · X)) → Safe ε (fun o => o.1.length = r.length ∧ o.2 ≠ k + mle s fun X => F fun j => folds o.1 (t j) X) (ea dE ch a r c)
  | [], _, _, i => ⟨rfl, i⟩
  | _ :: r, t, _, i => fun m => safe_chal d _ (ea_pr hF (r ++ s) (dE m) i) fun y z => (ea_safe k r (fun j => fold y (t j)) _ z).bind fun _ x => ⟨congrArg (· + 1) x.1, x.2⟩
end RecursiveVerifier
