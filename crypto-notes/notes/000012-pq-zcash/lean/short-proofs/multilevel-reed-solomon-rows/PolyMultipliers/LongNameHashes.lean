import PolyMultipliers.ShortKeyHash
import PolyMultipliers.LongNameFreshKey
/-! The two hashes for the rows of a long name. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F]

theorem keepsRank_comap {V V' Uu Y : Type} [AddCommGroup V] [Module B V] [AddCommGroup V'] [Module B V']
    [Fintype Uu] {name : Uu → V → Y} {d : ℕ} {ε : ℝ} (h : KeepsRank B name d ε) {f : V' →ₗ[B] V}
    (hf : Function.Injective f) : KeepsRank B (fun u g => name u (f g)) d ε := fun g₀ g hg =>
  h (f g₀) (fun a => f (g a)) (by
    simpa only [Function.comp_def, map_sub] using hg.map' f (LinearMap.ker_eq_bot.2 hf))

theorem rows_rankHash [Fintype B] {Xb : ℕ → B[X]} {Δ : B[X] →ₗ[B] B[X]} {θ : ℕ → B} {Pt : Finset B}
    {w kt τ d : ℕ} (hX : ∀ c, (Xb c).degree = c) (hΔ : ∀ c < w * kt, Δ (Xb c) = θ c • Xb c)
    (hθ : Set.InjOn θ (Set.Iio (w * kt))) (hP : w * kt + τ - 1 ≤ #Pt) :
    KeepsRank B (fun (u : Fin d → Pt → B) (π : Resp B (Fin w) 1 kt) =>
      rankHash Xb Δ τ u (concat fun i _ => π 0 i)) d (1 / Fintype.card B ^ (τ * d)) :=
  keepsRank_comap (hash_keepsRank hX hΔ hθ hP)
    (f := ⟨⟨fun (π : Resp B (Fin w) 1 kt) i _ => π 0 i, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    fun π π' e => _root_.funext fun a => _root_.funext fun i => by
      rw [Subsingleton.elim a 0]; exact congrFun (congrFun e i) ()

lemma Pr_determined {ι A C : Type} [Fintype ι] [Fintype A] (c : ι → A → C) (T : Finset ι) {p : ℝ}
    (h0 : 0 ≤ p) (hp : ∀ x ∈ T, ∀ v, Pr (fun a => c x a = v) ≤ p) (E : (ι → A) → Prop)
    (hE : ∀ κ κ', E κ → E κ' → (∀ x ∉ T, κ x = κ' x) → ∀ x ∈ T, c x (κ x) = c x (κ' x)) :
    Pr E ≤ p ^ #T := by
  rw [← Pr_equiv (Equiv.piEquivPiSubtypeProd (· ∈ T) fun _ => A).symm, Pr_swap]
  refine Pr_prod_le' (pow_nonneg h0 _) fun b => ?_
  by_cases h : ∃ a, E ((Equiv.piEquivPiSubtypeProd (· ∈ T) fun _ => A).symm (a, b))
  swap
  · exact (Pr_false fun a ha => h ⟨a, ha⟩).trans_le (pow_nonneg h0 _)
  obtain ⟨a₀, h⟩ := h
  have e : ∏ x : T, Pr (fun a => c x a = c x (a₀ x)) ≤ p ^ #T :=
    (prod_le_prod₀ (s := univ) (fun _ _ => Pr_nonneg _) fun (x : T) _ => hp x.1 x.2 _).trans_eq
      (by simp)
  refine le_trans ?_ e
  rw [← Pr_pi]
  convert Pr_mono (α := T → A) (F := fun a => ∀ x : T, c x (a x) = c x (a₀ x)) ?_
  intro a ha x
  simpa using hE _ _ ha h (fun y hy => by simp [hy]) x x.2

lemma graded_kill {Xb : ℕ → B[X]} (hX : ∀ c, (Xb c).degree = c) {Pt : Finset B} {τ : ℕ} {d : Pt → F}
    (h : ∀ j < τ, ∑ x : Pt, (Xb j).eval x.1 • d x = 0) :
    ∀ c ≤ τ, ∀ q : B[X], q.degree < c → ∑ x : Pt, q.eval x.1 • d x = 0 := by
  intro c
  induction c with
  | zero => exact fun _ q hq => by simp [show q = 0 by simpa using hq]
  | succ c ih =>
    intro hc q hq
    obtain ⟨a, ha⟩ := graded_top hX hq
    have := ih (by omega) _ ha
    simp only [eval_sub, eval_smul, sub_smul, sum_sub_distrib, smul_assoc, ← smul_sum, h c hc] at this
    simpa using this

theorem rows_key [Fintype F] {Xb : ℕ → B[X]} (hX : ∀ c, (Xb c).degree = c) {Pt : Finset B}
    {w kt τ : ℕ} (hP : kt + τ - 1 ≤ #Pt) :
    KeepsRank B (fun (κ : Pt → F × F) (π : Resp B (Fin w) 1 kt) (j : Fin τ) => ∑ x : Pt,
      (Xb j).eval x.1 • ((κ x).1 * ∑ i : Fin w, (π 0 i).1.eval x.1 • (κ x).2 ^ (i : ℕ))) 1
      ((w / Fintype.card F) ^ τ) := by
  intro g₀ g hg
  obtain ⟨i₀, h0⟩ : ∃ i, ((g 0 - g₀) 0 i).1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg.ne_zero 0 (_root_.funext fun a => _root_.funext fun i => by
      rw [Subsingleton.elim a 0]; exact Subtype.ext (hc i))
  generalize hπ : g 0 - g₀ = π at h0
  obtain ⟨T, hT, hc⟩ : ∃ T ⊆ ({x | (π 0 i₀).1.eval x.1 ≠ 0} : Finset Pt), #T = τ := by
    refine exists_subset_card_eq ?_
    have a := card_filter_add_card_filter_not (s := (univ : Finset Pt)) fun x => (π 0 i₀).1.eval x.1 = 0
    have b : #{x : Pt | (π 0 i₀).1.eval x.1 = 0} ≤ (π 0 i₀).1.natDegree :=
      (card_le_card_of_injOn (t := (π 0 i₀).1.roots.toFinset) Subtype.val (fun x hx => by
        have : (π 0 i₀).1.eval x.1 = 0 := (mem_filter.1 hx).2
        exact Multiset.mem_toFinset.2 ((mem_roots h0).2 this)) Subtype.val_injective.injOn).trans
        ((Multiset.toFinset_card_le _).trans (card_roots' _))
    have c := ((deg_lt_iff _ _).1 (mem_degreeLT.1 (π 0 i₀).2)).resolve_left h0
    rw [card_univ, Fintype.card_coe] at a
    simp only [ne_eq]
    omega
  have key := Pr_determined (fun (x : Pt) (a : F × F) =>
      a.1 * ∑ i : Fin w, (π 0 i).1.eval x.1 • a.2 ^ (i : ℕ)) T (p := w / Fintype.card F) (by positivity)
    (fun x hx v => ?_) (fun κ => ∀ j < τ, ∑ x : Pt, (Xb j).eval x.1 •
      ((κ x).1 * ∑ i : Fin w, (π 0 i).1.eval x.1 • (κ x).2 ^ (i : ℕ)) = 0) fun κ κ' a b e x hx => ?_
  · rw [hc] at key
    refine le_trans ?_ key
    convert Pr_mono (α := Pt → F × F) ?_
    intro κ h j hj
    have := sub_eq_zero.2 (congrFun (h 0) ⟨j, hj⟩)
    simpa only [← hπ, Pi.sub_apply, Submodule.coe_sub, eval_sub, sub_smul, sum_sub_distrib, mul_sub,
      smul_sub] using this
  · let p : F[X] := poly fun i : Fin w => algebraMap B F ((π 0 i).1.eval x.1)
    have hp : p ≠ 0 := fun e => (mem_filter.1 (hT hx)).2 (by
      simpa using congrFun (poly_inj (e.trans (show 0 = poly 0 by simp [poly]))) i₀)
    have hv : ∀ α : F, ∑ i : Fin w, (π 0 i).1.eval x.1 • α ^ (i : ℕ) = p.eval α := fun α => by
      simp [p, poly, eval_finsetSum, Algebra.smul_def]
    have h1 := Pr_zero hp (natDegree_le_pred (poly_degree _))
    rw [Nat.cast_pred i₀.pos] at h1
    rw [Pr_swap]
    refine (Pr_prod_le (Bad := fun α => p.eval α = 0) (q := 1 / Fintype.card F) zero_le_one
      (by positivity) (fun _ _ => Pr_le_one _) fun α hα => ?_).trans ?_
    · refine (Pr_le_of_card (n := 1) (card_le_one.2 fun u hu u' hu' => ?_)).trans_eq (by simp)
      simp only [mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap, hv] at hu hu'
      exact mul_right_cancel₀ hα (hu.trans hu'.symm)
    · rw [sub_div] at h1
      linarith
  · have hx0 := card_erase_lt_of_mem hx
    have := graded_kill hX (τ := τ) (d := fun x : Pt =>
        (κ x).1 * ∑ i : Fin w, (π 0 i).1.eval x.1 • (κ x).2 ^ (i : ℕ) -
        (κ' x).1 * ∑ i : Fin w, (π 0 i).1.eval x.1 • (κ' x).2 ^ (i : ℕ))
      (fun j hj => by simp only [smul_sub, sum_sub_distrib, a j hj, b j hj, sub_self]) τ le_rfl
      (∏ y ∈ T.erase x, (X - C y.1)) ((deg_lt_iff _ _).2 (Or.inr (by
        rw [natDegree_finsetProd_X_sub_C_eq_card]; omega)))
    rw [sum_eq_single x (fun y _ hy => ?_) (by simp), smul_eq_zero, sub_eq_zero] at this
    · refine this.resolve_left ?_
      rw [eval_prod]
      exact prod_ne_zero_iff.2 fun y hy h => (mem_erase.1 hy).1 (Subtype.ext (by
        simpa [sub_eq_zero, eq_comm] using h))
    · by_cases hyT : y ∈ T
      · rw [eval_prod, prod_eq_zero (mem_erase.2 ⟨hy, hyT⟩) (by simp), zero_smul]
      · rw [e y hyT, sub_self, smul_zero]
end PolyMultLevels
