import Vrf.Math.Draws
import Vrf.Math.Tape
import Common.Tools.Subgaussian
/-! # A random oracle whose law depends on the number of points so far, and tables drawn whole on a finite part -/
noncomputable section
namespace Vrf.Math.Counted
open Classical Common Common.Subgaussian Function
open scoped ENNReal
variable {Q X Y Z α β ι κ : Type} {R : Q → Type} {V : Z → Type}

/-! ## Independent draws -/
-- As Vrf.Lattice.Secrecy.pi_comp.
theorem pi_comp [Fintype ι] [Fintype κ] (P : κ → PMF β) {f : ι → κ} (hf : Injective f) :
    (pi P).map (· ∘ f) = pi fun i => P (f i) := by
  ext z
  let g (k : κ) (b : β) : ℝ≥0∞ := ∏ i, if f i = k then ind (b = z i) else 1
  have e (y : κ → β) : ind (y ∘ f = z) = ∏ k, g k (y k) := by
    rw [Finset.prod_comm]
    simp only [Finset.prod_ite_eq, Finset.mem_univ, if_true, funext_iff, ind, Fintype.prod_ite_zero, Finset.prod_const_one]
    exact if_congr .rfl rfl rfl
  rw [← mean_ind_eq, mean_map]
  simp only [e]
  rw [mean_pi_prod, pi_apply, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ⟨f, hf⟩)), Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [g, Embedding.coeFn_mk, hf.eq_iff, Finset.prod_ite_eq', Finset.mem_univ, if_true, mean_ind_eq]
  · intro k _ hk
    have : ∀ i, f i ≠ k := fun i e => hk (Finset.mem_map.2 ⟨i, Finset.mem_univ _, e⟩)
    simp [g, this]
/-- One table, with the places of c read from another table at distinct places. -/
theorem mean_merge [Fintype ι] [Fintype κ] (ξ : PMF β) (τ : κ → PMF β) (c : κ → Prop) [DecidablePred c] (f : κ → ι)
    (hf : ∀ p p', c p → c p' → f p = f p' → p = p') (g : (κ → β) → ℝ≥0∞) :
    mean (pi fun _ : ι => ξ) (fun v => mean (pi τ) fun t => g fun p => if c p then v (f p) else t p) =
      mean (pi fun p => if c p then ξ else τ p) g := by
  have inj : Injective fun p => if c p then Sum.inl (f p) else Sum.inr p := fun p p' h => by
    by_cases a : c p <;> by_cases b : c p' <;> simp only [a, b, if_true, if_false, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    exacts [hf p p' a b h, h]
  have := pi_comp (Sum.elim (fun _ => ξ) τ) inj
  simp only [apply_ite (Sum.elim (fun _ => ξ) τ), Sum.elim_inl, Sum.elim_inr] at this
  rw [← this, mean_map, pi_sum]
  simp only [mean_bind, mean_map, Sum.elim_inl, Sum.elim_inr]
  refine mean_congr _ fun v _ => mean_congr _ fun t _ => congrArg g (funext fun p => ?_)
  by_cases a : c p <;> simp [a]
/-- The laws of places that are not read do not matter. -/
theorem mean_unread [Fintype κ] {P P' : κ → PMF β} (c : κ → Prop) (h : ∀ p, c p → P p = P' p) {g : (κ → β) → ℝ≥0∞}
    (hg : ∀ t t', (∀ p, c p → t p = t' p) → g t = g t') : mean (pi P) g = mean (pi P') g := by
  have : P = fun p => if c p then P' p else P p := funext fun p => by split_ifs with a; exacts [h p a, rfl]
  rw [this, ← Draws.mean_pick]
  exact mean_congr _ fun t _ => (mean_congr _ fun t' _ => hg _ _ fun p a => if_pos a).trans (mean_const _ _)
theorem mean_pi_curry [Fintype ι] [Fintype κ] (P : ι → κ → PMF β) (g : (ι → κ → β) → ℝ≥0∞) :
    mean (pi fun i => pi (P i)) g = mean (pi fun x : ι × κ => P x.1 x.2) fun v => g v.curry := by
  rw [← mean_map (f := curry)]; congr 1; ext z
  refine Eq.trans ?_ (map_equiv_apply _ (Equiv.curry ι κ β) z).symm
  simp only [pi_apply, Fintype.prod_prod_type]; rfl

/-! ## A program that calls finitely many points -/
theorem lazy_finite (S : Z → Prop) [DecidablePred S] [Fintype {z // S z}] (ν : (z : Z) → PMF (V z)) (d : (z : Z) → V z) (p : Prog Z V α)
    (hp : p.Calls (fun z => decide (¬ S z)) 0) (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (lazy ν p T) φ = mean (pi fun z : {z // S z} => ν z) fun g =>
      mean (fixed (fun z => (T z).getD (if h : S z then g ⟨z, h⟩ else d z)) p) φ := by
  induction p generalizing T with
  | ret a => simp [lazy, fixed]
  | draw l k ih => simp only [lazy, fixed, mean_bind, fun b => ih b (hp b)]; exact mean_comm _ _ _
  | ask z k ih =>
    have hz : S z := by simpa using hp.1
    have ih' (v) := ih v (by simpa using hp.2 v)
    cases hT : T z with
    | some v => simp only [lazy, fixed, hT, Option.getD_some, ih']
    | none =>
      simp only [lazy, fixed, hT, Option.getD_none, mean_bind, ih', dif_pos hz]
      rw [Tape.pi_update _ ⟨z, hz⟩]
      refine congrArg _ (funext fun v => congrArg _ (funext fun g => ?_))
      rw [@update_self _ _ (_)]
      congr 2; funext y
      by_cases e : y = z
      · subst e; simp [hT, hz]
      · rw [update_of_ne e]; split_ifs with h
        · rw [@update_of_ne _ _ (_) _ _ fun h' => e (congrArg Subtype.val h')]
        · rfl

/-! ## The counted oracle -/
variable [DecidableEq X] (key : Q → X) (out : (x : Q) → Y → R x)
/-- The value at a new point has the law W c if c points came before. A call x reads the point key x. -/
def host (W : ℕ → PMF Y) (x : Q) (s : (X → Option Y) × ℕ) : PMF (R x × (X → Option Y) × ℕ) :=
  (s.1 (key x)).elim ((W s.2).map fun v => (out x v, update s.1 (key x) (some v), s.2 + 1)) fun v => .pure (out x v, s)
/-- The mean of φ over the result. -/
def run (W : ℕ → PMF Y) (p : Prog Q R α) (s : (X → Option Y) × ℕ) (φ : α → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (host key out W) p s) fun r => φ r.1
variable {W W' : ℕ → PMF Y} {φ : α → ℝ≥0∞}
theorem run_ret (a : α) (s) : run key out W (.ret a) s φ = φ a := mean_pure _ _
theorem run_draw (l : PMF β) (k : β → Prog Q R α) (s) :
    run key out W (.draw l k) s φ = mean l fun b => run key out W (k b) s φ := mean_bind _ _ _
theorem run_ask (x : Q) (k : R x → Prog Q R α) (T c) : run key out W (.ask x k) (T, c) φ = (T (key x)).elim
    (mean (W c) fun v => run key out W (k (out x v)) (update T (key x) (some v), c + 1) φ)
    fun v => run key out W (k (out x v)) (T, c) φ := by
  simp only [run, lawWith, host, mean_bind]; cases T (key x) <;> simp
/-- Only the laws with the numbers c, …, c + n - 1 matter. -/
theorem run_calls {p : Prog Q R α} {n : ℕ} (hp : Law.Calls (fun _ => true) p n) (T c)
    (h : ∀ j, c ≤ j → j < c + n → W j = W' j) : run key out W p (T, c) φ = run key out W' p (T, c) φ := by
  induction p generalizing n T c with
  | ret a => simp only [run_ret]
  | draw l k ih => simp only [run_draw]; exact mean_congr _ fun b hb => ih b (hp b hb) T c h
  | ask x k ih =>
    have n1 : 1 ≤ n := hp.1
    simp only [run_ask]
    cases T (key x) with
    | some v => exact ih _ (hp.2 _) T c fun j a b => h j a (by simp at b; omega)
    | none =>
      simp only [Option.elim, h c le_rfl (by omega)]
      exact mean_congr _ fun v _ => ih _ (hp.2 _) _ _ fun j a b => h j (by omega) (by simp at b; omega)
theorem run_from (p : Prog Q R α) (T c) (h : ∀ j, c ≤ j → W j = W' j) :
    run key out W p (T, c) φ = run key out W' p (T, c) φ := by
  induction p generalizing T c with
  | ret a => simp only [run_ret]
  | draw l k ih => simp only [run_draw]; exact mean_congr _ fun b _ => ih b T c h
  | ask x k ih =>
    simp only [run_ask]
    cases T (key x) with
    | some v => exact ih _ T c h
    | none => simp only [Option.elim, h c le_rfl]; exact mean_congr _ fun v _ => ih _ _ _ fun j a => h j (by omega)
/-- A draw that only the law number q reads may be made there. -/
theorem run_late (ξ : PMF β) (U : β → ℕ → PMF Y) (q : ℕ) (h : ∀ b j, j ≠ q → U b j = W j) (hq : ξ.bind (U · q) = W q)
    (p : Prog Q R α) (T c) : mean ξ (fun b => run key out (U b) p (T, c) φ) = run key out W p (T, c) φ ∨ q < c := by
  induction p generalizing T c with
  | ret a => simp [run_ret]
  | draw l k ih =>
    refine or_iff_not_imp_right.2 fun hc => ?_
    simp only [run_draw]; rw [mean_comm]; exact mean_congr _ fun b _ => (ih b T c).resolve_right hc
  | ask x k ih =>
    refine or_iff_not_imp_right.2 fun hc => ?_
    simp only [run_ask]
    cases T (key x) with
    | some v => exact (ih _ T c).resolve_right hc
    | none =>
      simp only [Option.elim]
      by_cases e : c = q
      · subst e
        rw [← hq, mean_bind]
        exact mean_congr _ fun b _ => mean_congr _ fun v _ => run_from key out _ _ _ fun j a => h b j (by omega)
      · simp only [h _ c e]; rw [mean_comm]
        exact mean_congr _ fun v _ => (ih _ _ _).resolve_right (by omega)
/-- With one law for all numbers the oracle is a table drawn whole. -/
theorem run_const [Fintype ι] (ν : PMF Y) (at' : Q → ι) (e : ι → X) (he : Injective e) (p : Prog Q R α) (T c) :
    run (fun x => e (at' x)) out (fun _ => ν) p (T, c) φ = mean (pi fun _ : ι => ν) fun g =>
      mean (fixed (fun x => out x ((T (e (at' x))).getD (g (at' x)))) p) φ := by
  induction p generalizing T c with
  | ret a => simp [run_ret, fixed]
  | draw l k ih => simp only [run_draw, fixed, mean_bind, ih]; exact mean_comm _ _ _
  | ask x k ih =>
    simp only [run_ask, fixed]
    cases hT : T (e (at' x)) with
    | some v => simp only [Option.elim, Option.getD_some, ih]
    | none =>
      simp only [Option.elim, Option.getD_none, ih]
      rw [Tape.pi_update _ (at' x)]
      refine congrArg _ (funext fun v => congrArg _ (funext fun g => ?_))
      rw [update_self]
      congr 2; funext y
      by_cases h : at' y = at' x
      · simp [h, hT]
      · rw [update_of_ne h, update_of_ne fun h' => h (he h')]
end Vrf.Math.Counted
