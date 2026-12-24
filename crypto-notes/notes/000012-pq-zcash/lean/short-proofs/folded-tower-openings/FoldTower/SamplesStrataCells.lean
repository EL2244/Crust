import FoldTower.LineTables
import FoldTower.InstanceCoinDefinitions
/-! Samples, strata, merging coins, cells. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

lemma Pr_once {E : F → Prop} (h : ∀ y y', E y → E y' → y = y') : Pr E ≤ 1 / Fintype.card F := by
  simpa using Pr_le_of_card (E := E) (n := 1)
    (card_le_one.2 fun y hy y' hy' => h y y' (mem_filter.1 hy).2 (mem_filter.1 hy').2)

lemma Pr_eval {p : F[X]} (hp : p ≠ 0) {m : ℕ} (hm : p.natDegree ≤ m) :
    Pr (fun y => p.eval y = 0) ≤ m / Fintype.card F :=
  Pr_le_of_card ((card_le_degree_of_subset_roots fun y hy => by simpa [hp] using hy).trans hm)

section
variable {V : Type} [AddCommGroup V] [Module F V] {lag : Bool}
lemma fold_zero {h : ℕ} (y : F) : fold lag y (0 : Tab (h + 1) V) = 0 := by
  simpa using fold_smul (lag := lag) y (0 : F) (0 : Tab (h + 1) V)

/-- A nonzero table has a nonzero multilinear polynomial. -/
lemma foldAll_pr : ∀ {h : ℕ} {T : Tab h V}, T ≠ 0 →
    Pr (fun y : Fin h → F => foldAll lag y T = 0) ≤ h / Fintype.card F
  | 0, T, hT => (Pr_false fun y e => hT (funext fun b => by
      rw [Subsingleton.elim b ![]]; exact e)).trans_le (by positivity)
  | h + 1, T, hT => by
    rw [← Pr_equiv (Fin.consEquiv fun _ => F)]
    refine (Pr_prod_le (Bad := fun y => fold lag y T = 0) (q := h / Fintype.card F) zero_le_one
      (by positivity) (fun _ _ => Pr_le_one _) fun y hy => ?_).trans ?_
    · exact le_of_eq_of_le (Pr_congr fun ys => by simp [Fin.consEquiv, foldAll_cons]) (foldAll_pr hy)
    · have := Pr_once (E := fun y : F => fold lag y T = 0) fun y y' e e' => by_contra fun hy =>
        hT (line_unique hy (e.trans (fold_zero y).symm) (e'.trans (fold_zero y').symm))
      push_cast; rw [add_div]; linarith

/-- Put `u` for the variable `i`. -/
def subst {h : ℕ} (i : Fin h) (u : F) : Tab h V →ₗ[F] Tab h V where
  toFun S b := (1 - u) • S (Function.update b i false) + u • S (Function.update b i true)
  map_add' S S' := by funext b; simp only [Pi.add_apply]; module
  map_smul' a S := by funext b; simp only [Pi.smul_apply, RingHom.id_apply]; module

lemma foldAll_update (u : F) : ∀ {h : ℕ} (i : Fin h) (z : Fin h → F) (S : Tab h V),
    foldAll true (Function.update z i u) S = foldAll true z (subst i u S)
  | 0, i, _, _ => i.elim0
  | h + 1, i, z, S => by
    cases i using Fin.cases with
    | zero =>
      simp only [foldAll, Fin.tail_update_zero, Function.update_self]
      congr 1
      funext b
      simp [fold, slope, lo, hi, subst, Fin.update_cons_zero]; module
    | succ i =>
      simp only [foldAll, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        foldAll_update u i]
      congr 1
      funext b
      simp [fold, slope, lo, hi, subst, Fin.cons_update]; module
end

lemma one_sample {r ν : ℕ} {lag : Bool} {T : Tab r (Tab ν F)} (hT : T ≠ 0) :
    Pr (fun z : (Fin (r + 1) → F) × (Fin ν → F) =>
      foldAll true z.2 (foldAll lag (Fin.tail z.1) T) = 0) ≤ (r + ν : ℕ) / Fintype.card F := by
  refine (Pr_prod_le (Bad := fun y : Fin (r + 1) → F => foldAll lag (Fin.tail y) T = 0)
    (q := ν / Fintype.card F) zero_le_one (by positivity) (fun _ _ => Pr_le_one _)
    fun y hy => ?_).trans ?_
  · dsimp only
    convert foldAll_pr (F := F) (lag := true) hy
  have : Pr (fun y : Fin (r + 1) → F => foldAll lag (Fin.tail y) T = 0) ≤ r / Fintype.card F := by
    rw [← Pr_equiv (Fin.consEquiv fun _ => F)]
    exact Pr_prod_le' (by positivity) fun y =>
      le_of_eq_of_le (Pr_congr fun ys => by simp [Fin.consEquiv]) (foldAll_pr (lag := lag) hT)
  push_cast; rw [add_div]; linarith

namespace Code
variable (c : Code B F) {r τ : ℕ}

theorem kills_uniform : c.Kills (id : c.Pts τ (r + 1) → _) (((r + c.ν : ℕ) / Fintype.card F) ^ τ) := by
  intro T hT
  refine le_trans (le_of_eq ?_) (le_of_eq_of_le (Pr_pi fun (_ : Fin τ) (z : (Fin (r + 1) → F) × (Fin c.ν → F)) =>
    foldAll true z.2 (foldAll c.lag (Fin.tail z.1) T) = 0) ?_)
  · convert rfl <;> rfl
  · rw [Fin.prod_const]
    push_cast
    exact pow_le_pow_left₀ (Pr_nonneg _) (by exact_mod_cast one_sample hT) _

theorem kills_coded (i₁ i₂ : Fin c.ν) {x : Fin τ → F} (hx : x.Injective) :
    c.Kills (c.coded i₁ i₂ x : c.Pts τ (r + 1) → _) (((r + c.ν : ℕ) / Fintype.card F) ^ (τ - 3)) := by
  intro T hT
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  let e : Bool → Bool → F := fun a a' => T b (Function.update (Function.update w i₁ a) i₂ a')
  let p : F[X] := Cubic.toPoly ⟨e false false - e true false - e false true + e true true,
    e true true - e true false, e true false + e false true - 2 * e false false, e false false⟩
  have hu : p ≠ 0 := fun h => by
    obtain ⟨h1, h2, h3, h4⟩ := Cubic.ext_iff.1 ((Cubic.toPoly_eq_zero_iff _).1 h)
    have : ∀ a a', e a a' = 0 := by
      change _ = (0 : F) at h1 h2 h3 h4
      dsimp only at h1 h2 h3 h4
      rintro (_ | _) (_ | _)
      exacts [h4, by linear_combination h4 + h2 - h1, by linear_combination h3 + h4 - h2 + h1,
        by linear_combination h3 + h4 + h1]
    exact hw (by simpa [e] using this (w i₁) (w i₂))
  obtain ⟨G, g1, g2⟩ := exists_subset_card_eq (s := {j | p.eval (x j) ≠ 0}) (n := τ - 3) (by
    have : #{j | p.eval (x j) = 0} ≤ 3 :=
      (card_le_card_of_injOn x (t := p.roots.toFinset) (fun j h => by simpa [hu] using h)
        hx.injOn).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_cubic_le))
    have := card_filter_add_card_filter_not (s := univ) fun j => p.eval (x j) = 0
    rw [card_univ, Fintype.card_fin] at this
    simp only [ne_eq]
    omega)
  let T' : Fin τ → Tab r (Tab c.ν F) := fun j b => subst i₁ (x j) (subst i₂ (x j ^ 2 + x j) (T b))
  refine le_trans (le_of_eq ?_) (le_of_eq_of_le (Pr_pi fun j (z : (Fin (r + 1) → F) × (Fin c.ν → F)) =>
    foldAll true z.2 (foldAll c.lag (Fin.tail z.1) (T' j)) = 0) ?_)
  · convert Pr_congr (α := c.Pts τ (r + 1)) fun ξ => ?_
    simp only [coded, foldAll_update, T', foldAll_map]
  · have : ((((r + c.ν : ℕ) / Fintype.card F : ℝ≥0) ^ (τ - 3) : ℝ≥0) : ℝ) =
        ∏ _j ∈ G, (((r + c.ν : ℕ) : ℝ) / Fintype.card F) := by rw [prod_const, g2]; simp
    rw [this]
    refine (prod_le_prod_of_subset_of_le_one₀ (subset_univ G) (fun _ _ => Pr_nonneg _)
      fun _ _ _ => Pr_le_one _).trans (prod_le_prod₀ (fun _ _ => Pr_nonneg _) fun j hj =>
        one_sample fun h => (mem_filter.1 (g1 hj)).2 (Eq.trans ?_ (congrFun (congrFun h b) w)))
    simp [p, e, T', subst, Cubic.toPoly]
    ring
end Code

theorem strata {X : Type} [Fintype X] {t : ℕ} (σ : Strata X t) : Spread σ.pts := by
  intro T
  have e : Pr (fun q => ∀ i, σ.pts q i ∈ T) =
      ∏ i : Σ g, Fin (σ.m g), Pr (fun x : σ.str i.1 i.2 => x.1 ∈ T) := by
    rw [← Pr_pi]
    convert Pr_congr (α := σ.Coin) fun q => ?_
    exact σ.num.forall_congr_right (q := fun i => (q i).1 ∈ T)
  have ht : t = ∑ g, σ.m g := by simpa using Fintype.card_congr σ.num
  rw [e, Fintype.prod_sigma, show ((#T : ℝ) / Fintype.card X) ^ t = ∏ g, ((#T : ℝ) / Fintype.card X) ^ σ.m g by
    rw [prod_pow_eq_pow_sum, ← ht]]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => Pr_nonneg _) fun g _ =>
    (amgm _ fun _ => Pr_nonneg _).trans (pow_le_pow_left₀
      (div_nonneg (sum_nonneg fun _ _ => Pr_nonneg _) (Nat.cast_nonneg _)) ?_ _)
  have h2 : ∑ s, #(σ.str g s ∩ T) ≤ #T := by
    rw [← card_biUnion fun i _ j _ hij => (σ.disj g hij).mono inter_subset_left inter_subset_left]
    exact card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
  simp only [Pr_mem, sum_div, div_div, ← Nat.cast_mul, σ.size]
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by positivity)

/-- Independent uniform points: `t` groups of one stratum, directly. -/
theorem spread_uniform {X : Type} [Fintype X] (t : ℕ) : Spread (id : (Fin t → X) → _) := by
  intro T
  refine le_of_eq (Eq.trans ?_ ((Pr_pi fun (_ : Fin t) (x : X) => x ∈ T).trans ?_))
  · convert rfl; rfl
  · rw [Fin.prod_const]; simp [Pr]

theorem merge_uniform {I : Type} [Fintype I] [DecidableEq I] : Merge (id : (I → F) → I → F) 1 := by
  intro e₀ e he
  by_cases h : e = 0
  · exact (Pr_false fun γ => by simpa [h] using he).trans_le (by positivity)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [← Pr_equiv (Equiv.funSplitAt i F).symm, Pr_swap, Nat.cast_one]
  refine Pr_prod_le' (by positivity) fun u => Pr_once fun y y' a a' => ?_
  have := sub_eq_zero.2 (add_left_cancel (a.trans a'.symm))
  rw [← sum_sub_distrib, sum_eq_single i (fun j _ hj => by simp [Equiv.funSplitAt, hj]) (by simp)] at this
  have h2 : (y - y') * e i = 0 := by simpa [Equiv.funSplitAt, sub_mul] using this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hi)

theorem merge_powers {I : Type} [Fintype I] {d : I → ℕ} (hd : d.Injective) (h0 : ∀ i, 0 < d i) {m : ℕ}
    (hm : ∀ i, d i ≤ m) : Merge (fun (γ : F) i => γ ^ d i) m := by
  intro e₀ e he
  refine le_of_eq_of_le (Pr_congr fun γ => ?_)
    (Pr_eval (p := C e₀ + ∑ i, monomial (d i) (e i)) (fun h => ?_) ?_)
  · simp [eval_finsetSum, mul_comm]
  · rcases he with he | he
    · have := congrArg (coeff · 0) h
      simp [coeff_monomial, (h0 _).ne'] at this
      exact he this
    · refine he (funext fun i => ?_)
      have := congrArg (coeff · (d i)) h
      simpa [coeff_monomial, coeff_C, (h0 _).ne', hd.eq_iff] using this
  · exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (hm i)))

theorem cellsOf_inj {k ν : ℕ} {idx : Fin k → Fin ν → Bool} (h : idx.Injective) :
    Function.Injective (cellsOf (F := F) idx) := fun g g' e => funext fun I => by
  simpa [cellsOf, h.eq_iff] using congrFun e (idx I)

theorem idx_exists {k ν : ℕ} (h : k ≤ 2 ^ ν) : ∃ idx : Fin k → Fin ν → Bool, idx.Injective :=
  let ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin ν → Bool) (by simpa using h)
  ⟨e, e.injective⟩

/-- Folding all variables evaluates the multilinear polynomial, in either basis. -/
theorem foldAll_eq {V : Type} [AddCommGroup V] [Module F V] (lag : Bool) :
    ∀ {h : ℕ} (y : Fin h → F) (f : Tab h V), foldAll lag y f =
      ∑ b, (∏ i, if b i then y i else if lag then 1 - y i else 1) • f b
  | 0, y, f => by simp [foldAll]; congr
  | h + 1, y, f => by
    rw [foldAll, foldAll_eq, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun b _ => ?_
    cases lag <;> simp [Fin.consEquiv, Fin.prod_univ_succ, fold, slope, lo, hi, Fin.tail] <;> module

theorem cellsOf_ext {k ν : ℕ} (idx : Fin k → Fin ν → Bool) (z : Fin ν → F) (g : Fin k → F) :
    foldAll true z (cellsOf (F := F) idx g) = ∑ I, g I * ∏ i, if idx I i then z i else 1 - z i := by
  simp only [foldAll_eq, cellsOf, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, mul_sum]
  rw [sum_comm]
  simp [mul_comm]
end FoldTowerTests
