import Vrf.Qrom.Proof.Samples.Copies
/-! # Samples, part five: registers that hold numbers of classical samples

In the uniform superposition of all orders, the numbers stand apart from the samples that they name. -/
noncomputable section
namespace Vrf.Qrom.Samples
open Classical Finset Function Sum Quantum Quantum.Unrolled Matrix
set_option linter.unusedSectionVars false
variable {J X Y : Type} {n m r : ℕ} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y] {p : Y → ℝ} {S : Regs}

def Distinct (κ : J → Option (Fin r)) : Prop := ∀ c c', κ c = κ c' → κ c = none ∨ c = c'
variable (r) in
def orders (sh : J → Bool) : ℕ := #{κ : J → Option (Fin r) | shape κ = sh ∧ Distinct κ}
theorem Distinct.perm {κ : J → Option (Fin r)} (τ : Equiv.Perm J) : Distinct (κ ∘ τ) ↔ Distinct κ :=
  ⟨fun h c c' e => by simpa using h (τ.symm c) (τ.symm c') (by simpa using e), fun h c c' e => by simpa using h (τ c) (τ c') e⟩
theorem orders_perm (sh : J → Bool) (τ : Equiv.Perm J) : orders r (sh ∘ τ) = orders r sh :=
  (card_equiv (τ.symm.arrowCongr (Equiv.refl _)) fun κ => by
    have : shape (κ ∘ τ) = sh ∘ τ ↔ shape κ = sh := τ.surjective.injective_comp_right.eq_iff (a := shape κ)
    simp only [mem_filter, mem_univ, true_and]
    exact (and_congr this (Distinct.perm τ)).symm).symm
theorem law_named (one : ∑ y, p y = 1) {κ : J → Option (Fin r)} (h : Distinct κ) (ρ : J → Option Y) :
    ∑ s : Fin r → Y, (∏ i, p (s i)) * (if (fun c => (κ c).map s) = ρ then 1 else 0) = if shape κ = shape ρ then wt p ρ else 0 := by
  split_ifs with sh
  swap
  · exact sum_eq_zero fun s _ => by rw [if_neg fun e => sh (by subst e; funext c; simp [shape]), mul_zero]
  have nil (c) : κ c = none ↔ ρ c = none := by
    have := congrFun sh c
    cases e : κ c <;> cases e' : ρ c <;> simp_all [shape]
  have e (s : Fin r → Y) : (∏ i, p (s i)) * (if (fun c => (κ c).map s) = ρ then 1 else 0) =
      ∏ i, p (s i) * if ∀ c, κ c = some i → ρ c = some (s i) then 1 else 0 := by
    rw [prod_mul_distrib, Fintype.prod_boole]
    suffices k : (fun c => (κ c).map s) = ρ ↔ ∀ i c, κ c = some i → ρ c = some (s i) by simp only [k]; congr
    refine ⟨fun e i c hc => by subst e; simp [hc], fun H => funext fun c => ?_⟩
    cases hc : κ c with
    | none => exact ((nil c).1 hc).symm
    | some i => exact (H i c hc).symm
  simp only [e]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i y => p y * if ∀ c, κ c = some i → ρ c = some y then 1 else 0,
    wt, ← prod_fiberwise univ κ, Fintype.prod_option, prod_eq_one (s := filter _ _) fun c hc => by rw [(nil c).1 (mem_filter.1 hc).2]; rfl, one_mul]
  refine prod_congr rfl fun i _ => ?_
  by_cases ex : ∃ c, κ c = some i
  · obtain ⟨c, hc⟩ := ex
    have u (c') : κ c' = some i ↔ c' = c := ⟨fun e => (h c' c (e.trans hc.symm)).resolve_left (by simp [e]), fun e => e ▸ hc⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt (nil c).2 (by simp [hc]))
    rw [show filter (fun c' => κ c' = some i) univ = {c} by ext; simp [u], prod_singleton, hy]
    simp [u, hy, w₀]
  · simp [not_exists.1 ex, one]
theorem mean_named (one : ∑ y, p y = 1) (F : (J → Option Y) → ℝ) :
    ∑ s : Fin r → Y, (∏ i, p (s i)) * ∑ κ : J → Option (Fin r), (if Distinct κ then F fun c => (κ c).map s else 0) =
      ∑ ρ, orders r (shape ρ) * (wt p ρ * F ρ) := by
  simp only [mul_sum, orders, card_filter, Nat.cast_sum, sum_mul]
  rw [sum_comm, sum_comm (γ := J → Option Y)]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : Distinct κ
  · have e (s : Fin r → Y) : F (fun c => (κ c).map s) = ∑ ρ, (if (fun c => (κ c).map s) = ρ then 1 else 0) * F ρ := by simp
    simp only [h, if_true, e, mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    rw [← sum_mul, law_named one h]; simp
  · simp [h]

/-- The simulator's vector on the samples `s`, for a state `G` on what the places hold. -/
def lift (s : Fin r → Y) (G : (Place X n m → Option Y) × S.Basis → ℂ) (z : (regs S X n m r).Basis) : ℂ :=
  if (∀ i, (z.1 i).2 = none) ∧ Distinct z.2.2.2 then G (fun c => (z.2.2.2 c).map s, (split z).1) / (√(#(fresh X n m r)) : ℝ) else 0
variable (r) in
/-- The state lives on shapes with as many orders as the first shape. -/
def Orbit (G : (Place X n m → Option Y) × S.Basis → ℂ) : Prop := ∀ κ z, orders r (shape κ) ≠ #(fresh X n m r) → G (κ, z) = 0
theorem mass_lift (one : ∑ y, p y = 1) (pos : (fresh X n m r).Nonempty) {G : (Place X n m → Option Y) × S.Basis → ℂ} (h : Orbit r G) :
    ∑ s : Fin r → Y, (∏ i, p (s i)) * mass (lift s G) = sq (wt₂ p) G := by
  have Z : (0 : ℝ) < #(fresh X n m r) := by exact_mod_cast pos.card_pos
  have e (s : Fin r → Y) : mass (lift s G) = ∑ z, ∑ κ : Place X n m → Option (Fin r),
      if Distinct κ then ‖G (fun c => (κ c).map s, z)‖ ^ 2 / #(fresh X n m r) else 0 := by
    refine (sum_split split fun y c => ‖if (∀ i, c.1 i = none) ∧ Distinct c.2 then
      G (fun k => (c.2 k).map s, y) / (√(#(fresh X n m r)) : ℝ) else 0‖ ^ 2).trans (sum_congr rfl fun z _ => ?_)
    rw [Fintype.sum_prod_type, sum_eq_single (fun _ => none) (fun a _ ha => sum_eq_zero fun κ _ => by
      rw [if_neg fun c => ha (funext c.1)]; simp) (by simp)]
    refine sum_congr rfl fun κ _ => ?_
    by_cases d : Distinct κ <;> simp [d, div_pow, Real.sq_sqrt Z.le]
  simp only [e, mul_sum (s := (univ : Finset S.Basis))]
  rw [sum_comm, sq, Fintype.sum_prod_type_right fun a => wt₂ p a * ‖G a‖ ^ 2]
  refine sum_congr rfl fun z _ => (mean_named one fun ρ => ‖G (ρ, z)‖ ^ 2 / #(fresh X n m r)).trans (sum_congr rfl fun ρ _ => ?_)
  by_cases c : orders r (shape ρ) = #(fresh X n m r)
  · rw [c, wt₂]; field_simp
  · simp [h ρ z c]
theorem Orbit.tst {G : (Place X n m → Option Y) × S.Basis → ℂ} (h : Orbit r G) (q t i) : Orbit r (tst q t i G) := by
  intro κ z c
  have k {κ : Place X n m → Option Y} (c : orders r (shape κ) ≠ #(fresh X n m r)) (x τ) : orders r (shape (mv x τ κ)) ≠ #(fresh X n m r) :=
    fun e => c ((orders_perm _ _).symm.trans e)
  simp only [Samples.tst, h _ z c, h _ z (k (k (k c _ _) _ _) _ _), h _ z (k (k c _ _) _ _)]
  simp
theorem lift_move (s : Fin r → Y) (G : (Place X n m → Option Y) × S.Basis → ℂ) (q τ) (z) :
    lift s G (move q τ z) = lift s (fun a => G (mv (q a.2.1) τ a.1, a.2)) z := by
  have : shape (fun c => (z.2.2.2 c).map s) = fun c => (z.2.2.2 c).isSome := by funext c; simp [shape]
  refine if_congr (and_congr Iff.rfl (Distinct.perm _)) ?_ rfl
  simp only [mv, this]
  rfl
theorem lift_test (s : Fin r → Y) (G : (Place X n m → Option Y) × S.Basis → ℂ) (q t i) :
    (1 + pull (move q (trade t i)) * (pull (move q flip) - 1) * ((m + 1 : ℂ)⁻¹ • ∑ j, pull (move q (trade t j)))) *ᵥ lift s G =
      lift s (tst (fun z => q z.1) t i G) := by
  funext z
  simp only [add_mulVec, one_mulVec, ← mulVec_mulVec, pull_mulVec, sub_mulVec, smul_mulVec, sum_mulVec, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Finset.sum_apply, lift_move, smul_eq_mul]
  unfold lift
  split_ifs
  · simp only [tst, sum_sub_distrib, ← sum_div]; ring
  · simp
theorem widen_apply {S' : Regs} {C : Type} [Fintype C] (e : S'.Basis ≃ S.Basis × C) (M : Matrix S.Basis S.Basis ℂ) (ψ z) :
    (widen e M *ᵥ ψ) z = ∑ y, M (e z).1 y * ψ (e.symm (y, (e z).2)) := by
  simp only [mulVec, dotProduct, widen, of_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => by simp
theorem lift_widen (s : Fin r → Y) (G : (Place X n m → Option Y) × S.Basis → ℂ) (M : Matrix S.Basis S.Basis ℂ) :
    widen split M *ᵥ lift s G = lift s fun a => (M *ᵥ fun z => G (a.1, z)) a.2 := by
  funext z
  rw [widen_apply]
  unfold lift
  by_cases c : (∀ i, (z.1 i).2 = none) ∧ Distinct z.2.2.2
  · rw [if_pos c]
    simp only [mulVec, dotProduct, sum_div]
    exact sum_congr rfl fun y _ => (congrArg _ (if_pos c)).trans (mul_div_assoc _ _ _).symm
  · rw [if_neg c]
    exact sum_eq_zero fun y _ => (congrArg _ (if_neg c)).trans (mul_zero _)
end Vrf.Qrom.Samples
