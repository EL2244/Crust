import TowerZeroKnowledge.SealedTreeCosets
/-! One level: seeds of many groups from one pairwise independent key, each group shown through one of finitely many windows chosen from all digests. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs.CosetLeafHiding
variable {G A X K Y Z Sg : Type} [Fintype G] [Fintype Y] [Fintype Sg] [Fintype X] [Nonempty X]
theorem av_upd (g : G) (f : (G → X) → ℝ) : av f = av fun z : G → X => av fun x => f (Function.update z g x) := by
  let e : (G → X) × X ≃ (G → X) × X := Function.Involutive.toPerm (fun p => (Function.update p.1 g p.2, p.1 g)) fun p => by simp
  exact (((av_prod fun p : (G → X) × X => f p.1).trans (congrArg av (funext fun z => av_const (f z)))).symm.trans (av_equiv e _).symm).trans (av_prod _)
theorem av_le {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g := div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)
theorem av_sum (f : G → X → ℝ) : av (fun x => ∑ g, f g x) = ∑ g, av (f g) := by simp only [av, ← sum_div]; rw [sum_comm]
theorem dv_avg {O : Type} {δ : X → ℝ} {P Q : X → (O → ℝ) → ℝ} (hQ : ∀ x, IsEx (Q x)) (h : ∀ x, DV (δ x) (P x) (Q x)) : DV (av δ) (fun ψ => av (P · ψ)) fun ψ => av (Q · ψ) := fun ψ => by
  have c := cardV_pos (V := X)
  have pos : ∀ x, 0 < Q x fun o => Real.exp (ψ o) := fun x => (hQ x).pos _ fun _ => Real.exp_pos _
  have j := jensen_exp (fun _ : X => (Fintype.card X : ℝ)⁻¹) (fun x => Real.log (Q x fun o => Real.exp (ψ o))) (fun _ => by positivity) (by simp [c.ne'])
  simp only [fun x => Real.exp_log (pos x), ← div_eq_inv_mul, ← sum_div] at j
  have l := Real.log_le_log (Real.exp_pos _) j
  rw [Real.log_exp] at l
  refine (av_le fun x => h x ψ).trans ?_
  simp only [av, sum_add_distrib, add_div]; exact add_le_add le_rfl l
variable (F : G → Sg → A → Y) (π : Y → Z) (D : G → A → Z) (sel : (G → Z) → G → Sg)
def cut (w : G → A) (g : G) : Y := F g (sel (fun g => D g (w g)) g) (w g)
variable {F π D} (hF : ∀ g σ a, π (F g σ a) = D g a)
include hF
theorem change (t : X → A) (Φ : (G → Y) → ℝ) : (av fun z : G → X => Φ (cut F D sel fun g => t (z g))) =
    ∑ y : G → Y, (∏ g, (#{x | F g (sel (fun g => π (y g)) g) (t x) = y g} : ℝ) / Fintype.card X) * Φ y := by
  rw [av, ← sum_fiberwise (g := fun z : G → X => cut F D sel fun g => t (z g)), sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl (g := fun _ => Φ y) fun x y => by rw [(mem_filter.mp y).2], sum_const, nsmul_eq_mul, prod_div_distrib, ← Nat.cast_prod, ← Fintype.card_piFinset, prod_const, ← Nat.cast_pow,
    card_univ, ← Fintype.card_fun, mul_div_right_comm]
  congr 4; ext z
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  refine ⟨?_, fun e => funext fun g => ?_⟩
  · rintro rfl g; simp only [cut, hF]
  · rw [cut, show (fun g => D g (t (z g))) = fun g => π (y g) from funext fun g => by rw [← e g, hF]]; exact e g
variable [AddCommGroup A] [Fintype A] [Fintype K] [Nonempty K] (B : K → X → A)
theorem level_key (k : K) (a : A) : DV (∑ g, ∑ σ, chi2 (Pk B (fun p => F g σ p.1) k a) (P0 fun p : A × X => F g σ p.1))
    (fun ψ => av fun z : G → X => ψ (cut F D sel fun g => a + B k (z g))) fun ψ => av fun w => ψ (cut F D sel w) := fun ψ => by
  let p := fun (y : G → Y) g => Pk B (fun p => F g (sel (fun g => π (y g)) g) p.1) k a (y g)
  let q := fun (y : G → Y) g => P0 (fun p : A × X => F g (sel (fun g => π (y g)) g) p.1) (y g)
  have cp : ∀ Φ : (G → Y) → ℝ, (av fun z : G → X => Φ (cut F D sel fun g => a + B k (z g))) = ∑ y, (∏ g, p y g) * Φ y := change sel hF (a + B k ·)
  have cq : ∀ Φ : (G → Y) → ℝ, (av fun w => Φ (cut F D sel w)) = ∑ y, (∏ g, q y g) * Φ y := fun Φ => Eq.trans (by
    rw [← av_equiv (Equiv.arrowProdEquivProdArrow G (fun _ => A) fun _ => X).symm, av_prod]; exact congrArg av (funext fun w => (av_const _).symm)) (change sel hF (Prod.fst : A × X → A) Φ)
  have ac : ∀ y g, q y g = 0 → p y g = 0 := fun y g => Pk_eq_zero_of_P0 _ _ _ _ _
  have gb := gibbs (fun y => ∏ g, p y g) (fun y => ∏ g, q y g) ψ (fun _ => prod_nonneg fun _ _ => HashProofs.CompileCore.Pk_nonneg _ _ _ _ _) (fun _ => prod_nonneg fun _ _ => HashProofs.CompileCore.P0_nonneg _ _)
    (by simpa [av_const] using (cp fun _ => 1).symm) (by simpa [av_const] using (cq fun _ => 1).symm)
    (fun y e => by obtain ⟨g, m, z⟩ := prod_eq_zero_iff.mp e; exact prod_eq_zero m (ac y g z)) (fun y => Real.exp (ψ y)) fun _ => le_rfl
  simp only [cp ψ, cq fun y => Real.exp (ψ y)]
  refine gb.trans (add_le_add ((sum_le_sum fun y _ => by simpa only [div_one] using prod_log_le (p y) (q y) 1 one_pos (fun _ => HashProofs.CompileCore.Pk_nonneg _ _ _ _ _) (fun _ => HashProofs.CompileCore.P0_nonneg _ _) (ac y)).trans ?_) le_rfl)
  rw [← cp, av_sum]
  refine sum_le_sum fun g _ => ?_
  rw [av_upd g]
  refine (av_le fun z => ?_).trans (av_const _).le
  let σ : Z → Sg := fun d => sel (Function.update (fun g => D g (a + B k (z g))) g d) g
  let H : A × X → Y := fun u => F g (σ (D g u.1)) u.1
  have f : ∀ u y, F g (σ (D g u)) u = y ↔ F g (σ (π y)) u = y := fun u y => ⟨fun e => by rw [← e, hF], fun e => by rwa [← hF g (σ (π y)) u, e]⟩
  have e1 : ∀ y, Pk B H k a y = Pk B (fun p => F g (σ (π y)) p.1) k a y := fun y => by simp only [Pk, H, f]
  have e2 : ∀ y, P0 H y = P0 (fun p : A × X => F g (σ (π y)) p.1) y := fun y => by simp only [P0, H, f]
  refine le_trans (le_of_eq ?_) (show chi2 (Pk B H k a) (P0 H) ≤ _ from ?_)
  · rw [chi2_eq, sum_Pk_mul]
    refine congrArg av (funext fun x => ?_)
    have : (fun g' => D g' (a + B k (Function.update z g x g'))) = Function.update (fun g => D g (a + B k (z g))) g (D g (a + B k x)) := funext fun g' => by by_cases e : g' = g <;> simp [e]
    simp only [p, q, e1, e2, cut, hF, this, H, Function.update_self, σ]
  · simp only [chi2, e1, e2]; rw [sum_comm]
    exact sum_le_sum fun y _ => single_le_sum (f := fun s => (Pk B (fun p => F g s p.1) k a y - P0 (fun p : A × X => F g s p.1) y) ^ 2 / P0 (fun p : A × X => F g s p.1) y)
      (fun s _ => div_nonneg (sq_nonneg _) (HashProofs.CompileCore.P0_nonneg _ _)) (mem_univ _)
omit hF
theorem chi_inj {Y' : Type} [Fintype Y'] {e : Y' → Y} (i : Function.Injective e) (h : A × X → Y') : avgChi2 B (fun u => e (h u)) = avgChi2 B h := by
  refine congrArg (· / _) (sum_congr rfl fun k _ => sum_congr rfl fun a _ => (Fintype.sum_of_injective e i _ _ (fun y n => ?_) fun y => by simp only [Pk, P0, i.eq_iff]).symm)
  rw [show P0 (fun u => e (h u)) y = 0 by rw [P0, filter_false_of_mem fun u _ z => n ⟨_, z⟩]; simp, div_zero]
theorem av_chi (h : A × X → Y) : (av fun k => av fun a => chi2 (Pk B h k a) (P0 h)) = avgChi2 B h := by simp only [av, avgChi2, ← sum_div, div_div, mul_comm]
/-- a sealed part: seed A, digest D, an opening O at each place, from which the digest is recomputed -/
structure Seal (A Pl Z R : Type) where
  D : A → Z
  O : Pl → A → R
  rc : Pl → R → Z
  sp : ∀ p a, rc p (O p a) = D a
/-- a reader: from all digests it picks at most one place a part, and shows any function of digests and openings -/
structure Test (G Pl Z R O : Type) where
  sel : (G → Z) → G → Option Pl
  post : (G → Z × Option R) → O
variable {Pl R O : Type}
def run (τ : Test G Pl Z R O) (S : G → Seal A Pl Z R) (w : G → A) : O := τ.post (cut (fun g σ a => ((S g).D a, σ.map ((S g).O · a))) (fun g => (S g).D) τ.sel w)
/-- One level. The reader may depend on (and show) the key. -/
theorem level [Fintype Pl] [Fintype Z] [Fintype R] (hB : DU B) (τ : K → A → Test G Pl Z R O) (S : G → Seal A Pl Z R) :
    DV (Fintype.card G * ((Fintype.card Z + Fintype.card Pl * Fintype.card R) / Fintype.card X))
      (fun ψ => av fun k => av fun a => av fun z : G → X => ψ (run (τ k a) S fun g => a + B k (z g))) fun ψ => av fun k => av fun a => av fun w => ψ (run (τ k a) S w) := by
  refine dv_le (dv_avg (fun _ => ex_av fun _ => ex_av fun _ => isEx_pt _) fun k => dv_avg (fun _ => ex_av fun _ => isEx_pt _) fun a ψ =>
    level_key (F := fun g σ a => ((S g).D a, σ.map ((S g).O · a))) (D := fun g => (S g).D) (π := Prod.fst) (τ k a).sel (fun _ _ _ => rfl) B k a fun y => ψ ((τ k a).post y)) ?_
  simp only [av_sum]
  refine (sum_le_sum (g := fun _ => (Fintype.card Z + Fintype.card Pl * Fintype.card R : ℝ) / Fintype.card X) fun g _ => ?_).trans (by simp)
  simp only [av_chi]
  rw [Fintype.sum_option, add_div, mul_div_assoc]
  refine add_le_add ((chi_inj B (e := fun d => (d, none)) (fun _ _ e => congrArg Prod.fst e) fun u => (S g).D u.1).le.trans (leaf_hiding_primal B hB _))
    ((sum_le_sum (g := fun _ => (Fintype.card R : ℝ) / Fintype.card X) fun p _ => ?_).trans (by simp))
  simp only [← (S g).sp p]
  exact (chi_inj B (e := fun r => ((S g).rc p r, some r)) (fun _ _ e => Option.some.inj (congrArg Prod.snd e)) fun u => (S g).O p u.1).le.trans (leaf_hiding_primal B hB _)
#print axioms level
end TowerProofs.CosetLeafHiding
