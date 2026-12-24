import Vrf.Lattice.Proof.Unpred.Plan
import Vrf.Lattice.Proof.Streams.Main
import Vrf.Math.TableGauss.Main
import Common.Tools.GaussTail
import Vrf.Math.Cosets.Share
/-! # The laws of the matrices, of z and of the masks -/
noncomputable section
namespace Vrf.Lattice.Unpred
open Classical Common Vrf.Streams Vrf.Lattice.Streams Vrf.Leftover Finset Function
open scoped ENNReal

theorem drawn : Drawn := fun L q r n n' _ _ hg => (mean_le_add_excess _ _ hg).trans <| add_le_add le_rfl <|
  (excess_le_ofReal (Main.plant L q r n n').2.2.2).trans_eq (ENNReal.ofReal_toReal (event_ne_top _ _))
theorem anew_update {α : Type} [Fintype α] [Nonempty α] {n : ℕ} (i : Fin n) :
    Anew (unif (Fin n → α)) (unif α) fun s a => update s i a := fun g => by
  rw [unif_pi, mean_each_update _ i, mean_comm]
theorem Anew.map {α β α' β' : Type} {κ : PMF α} {μ : PMF β} {put put'} (h : Anew κ μ put) (f : α → α') (f' : β → β')
    (e : ∀ a b, f (put a b) = put' (f a) (f' b)) : Anew (κ.map f) (μ.map f') put' := fun g => by
  simp only [mean_map, ← e]; exact h _
theorem redraw : Redraw := fun P =>
  ⟨(anew_update 0).map _ _ fun _ _ => by simp [Shared.draw], (anew_update 1).map _ _ fun _ _ => by simp [Shared.draw],
    (anew_update 2).map _ _ fun _ _ => by simp [Shared.draw], (anew_update 3).map _ _ fun _ _ => by simp [Shared.draw],
    (anew_update 4).map _ _ fun _ _ => by simp [Shared.draw], (anew_update 5).map _ _ fun _ _ => by simp [Shared.draw]⟩

/-! ## Pairs -/
section
variable {α β Y : Type} {p : PMF Y}
theorem clash_one (E : Y → Y → Prop) : clash p 1 E = mean p fun y => mean p fun y' => ind (E y y') := by simp [clash]
theorem clash_mono {E E' : Y → Y → Prop} (h : ∀ y ∈ p.support, ∀ y' ∈ p.support, E y y' → E' y y') : clash p 1 E ≤ clash p 1 E' := by
  simp only [clash_one]; exact mean_mono _ fun y hy => mean_ind_mono _ (h y hy)
/-- A pair is related only if it is related otherwise, or one of the two is bad. -/
theorem clash_le_bad {E E' : Y → Y → Prop} {B : Y → Prop} (h : ∀ y y', ¬ B y → ¬ B y' → E y y' → E' y y') :
    clash p 1 E ≤ clash p 1 E' + 2 * mean p fun y => ind (B y) := by
  simp only [clash_one]
  refine (mean_mono _ fun y _ => mean_mono (g' := fun y' => ind (E' y y') + (ind (B y) + ind (B y'))) _ fun y' _ => ?_).trans_eq
    (by simp only [mean_add, mean_const, two_mul])
  exact (ind_mono (by have := h y y'; tauto)).trans ((ind_or_le ..).trans (add_le_add le_rfl (ind_or_le ..)))
/-- One link over a fresh draw. -/
theorem link_fresh (μ : PMF β) {E : β → Y → Y → Prop} {B : Y → Y → Prop} {δ : ℝ≥0∞}
    (h : ∀ y ∈ p.support, ∀ y' ∈ p.support, ¬ B y y' → mean μ (fun b => ind (E b y y')) ≤ δ) :
    mean μ (fun b => clash p 1 (E b)) ≤ clash p 1 B + δ := by
  simp only [clash_one]
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun y hy => ?_
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun y' hy' => ?_
  by_cases b : B y y'
  · exact (mean_ind_le_one ..).trans (ind_pos b ▸ le_self_add)
  · exact (h y hy y' hy' b).trans le_add_self
/-- One link of the chain: unless the inputs clash, the outputs clash with chance δ over the layer's matrix. -/
theorem link {κ : PMF α} {μ : PMF β} {put} (a : Anew κ μ put) {E B : α → Y → Y → Prop} {δ : ℝ≥0∞}
    (h : ∀ x, ∀ y ∈ p.support, ∀ y' ∈ p.support, ¬ B x y y' → mean μ (fun b => ind (E (put x b) y y')) ≤ δ) :
    mean κ (fun x => clash p 1 (E x)) ≤ mean κ (fun x => clash p 1 (B x)) + δ := by
  rw [a, ← mean_add_const]; exact mean_mono _ fun x _ => link_fresh μ (h x)
end

/-! ## States -/
variable {P : Params} {c : Fin P.T → ℤ}
theorem withC_fst {y : State P} (h : y ∈ (withC P c).support) : y.1 = c := by
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
theorem mean_z (g : Vec P.n0 → ℝ≥0∞) : mean (withC P c) (fun y => g y.2.1) = mean (vecLaw (gauss √P.var) _) g := by
  simp only [withC, Draw.exact, Draw.parts, both, mean_map, mean_bind, mean_const]
theorem mean_m2 (g : Blocks _ _ → ℝ≥0∞) :
    mean (withC P c) (fun y => g y.2.2.2) = mean (blocksLaw (gauss √(P.var * P.L2.Λ)) _ _) g := by
  simp only [withC, Draw.exact, Draw.parts, both, mean_map, mean_bind, mean_const]
/-- An exact state is a state by weight for a drawn c. -/
theorem mean_exact (g : State P → ℝ≥0∞) :
    mean (Draw.exact P) g = mean (Draw.exact P) fun y => mean (withC P y.1) g := by
  simp only [withC, Draw.exact, Draw.parts, both, mean_map, mean_bind, mean_const]
theorem class_le {σ : ℝ} (h : 4 ≤ σ) (r : ℤ) : mean (gauss σ) (fun x => ind (x ≡ r [ZMOD 4])) ≤ 1 / 3 := by
  have := (TableGauss.Main.classes σ 4 (by omega) h).1 r
  refine (le_of_eq (congrArg _ (funext fun x => by unfold ind; congr))).trans (this.trans ?_)
  have a : (1 : ℝ) ≤ (σ / 4) ^ 2 := one_le_pow₀ (by linarith)
  have b := Real.add_one_le_exp (2 * Real.pi ^ 2 * (σ / 4) ^ 2)
  have c : TableGauss.ripple ((σ / 4) ^ 2) * Real.exp (2 * Real.pi ^ 2 * (σ / 4) ^ 2) = 1 := by
    rw [TableGauss.ripple, ← Real.exp_add]; simp
  have d : 0 < TableGauss.ripple ((σ / 4) ^ 2) := Real.exp_pos _
  have e : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have f : 19 ≤ Real.exp (2 * Real.pi ^ 2 * (σ / 4) ^ 2) := by nlinarith
  rw [show (1 / 3 : ℝ≥0∞) = .ofReal (1 / 3) by simp [ENNReal.ofReal_inv_of_pos]]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast; nlinarith
/-- The two z agree modulo 4. -/
theorem clash_z (h : 16 ≤ P.var) : clash (withC P c) 1 (fun y y' => Agree4 y.2.1 y'.2.1) ≤ (1 / 3) ^ (256 * P.n0) := by
  rw [clash_one, mean_comm]
  refine mean_le _ fun y' _ => ?_
  rw [mean_z fun z => ind (Agree4 z y'.2.1)]
  simp only [Agree4, Vrf.Math.Cosets.ind_forall, vecLaw]
  refine (Gauss.mean_each_prod _ fun i (f : Fin 256 → ℤ) => ∏ k, ind (f k ≡ y'.2.1 i k [ZMOD 4])).trans_le ?_
  refine (prod_le_prod' (g := fun _ => (1 / 3) ^ 256) fun i _ => ?_).trans_eq (by simp [pow_mul])
  rw [Gauss.mean_each_prod _ fun k x => ind (x ≡ y'.2.1 i k [ZMOD 4])]
  refine (prod_le_prod' fun k _ => class_le (Real.le_sqrt_of_sq_le ?_) _).trans_eq (by simp)
  exact_mod_cast h
/-- Some last mask of layer 2 is large. -/
def Wide (y : State P) : Prop := ∃ i k, 2 ^ 21 ≤ |y.2.2.2 (Fin.last _) i k|
theorem wide_le (h0 : 0 < P.var) (h : 3000 * (2 * (P.var * P.L2.Λ)) ≤ 2 ^ 42) :
    mean (withC P c) (fun y => ind (Wide y)) ≤ (512 * P.n2 : ℕ) * 2⁻¹ ^ 3000 := by
  have ν : (0 : ℝ) < P.var * P.L2.Λ := by unfold Masked.Λ; positivity
  have one : mean (gauss √(P.var * P.L2.Λ)) (fun x => ind (2 ^ 21 ≤ |x|)) ≤ 2 * 2⁻¹ ^ 3000 := by
    have := (TableGauss.Main.masses _ (Real.sqrt_pos.2 ν)).2 (2 ^ 21) (by positivity)
    rw [← mean_ind, Real.sq_sqrt ν.le] at this
    refine (mean_ind_mono _ fun x _ hx => by exact_mod_cast hx).trans (this.trans ?_)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    refine mul_le_mul_right ?_ _
    rw [show (2⁻¹ : ℝ≥0∞) = .ofReal 2⁻¹ by simp [ENNReal.ofReal_inv_of_pos], ← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_trans (b := Real.exp ((3000 : ℕ) * -1)) (Real.exp_le_exp.2 ?_) ?_)
    · rw [div_le_iff₀ (by positivity)]
      have : (3000 * (2 * (P.var * P.L2.Λ)) : ℝ) ≤ 2 ^ 42 := by exact_mod_cast h
      push_cast; linarith
    · rw [Real.exp_nat_mul, Real.exp_neg]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])) _
  rw [show (fun y : State P => ind (Wide y)) = fun y => ind (∃ j ∈ (univ : Finset (Fin P.n2 × Fin 256)),
    2 ^ 21 ≤ |y.2.2.2 (Fin.last _) j.1 j.2|) by simp [Wide]]
  refine (mean_ind_exists_le ..).trans ((sum_le_sum (g := fun _ => 2 * 2⁻¹ ^ 3000) fun j _ => ?_).trans_eq ?_)
  · exact (mean_m2 fun m => ind (2 ^ 21 ≤ |m (Fin.last _) j.1 j.2|)).trans_le <|
      (Gauss.mean_each_coord _ (Fin.last _) fun v : Vec P.n2 => ind (2 ^ 21 ≤ |v j.1 j.2|)).trans_le <|
      (Gauss.mean_each_coord _ j.1 fun v : R => ind (2 ^ 21 ≤ |v j.2|)).trans_le <|
      (Gauss.mean_each_coord _ j.2 fun v : ℤ => ind (2 ^ 21 ≤ |v|)).trans_le one
  · simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1; push_cast; ring
end Vrf.Lattice.Unpred
