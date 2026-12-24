import LayoutProtocol.HighCostSteps
/-! The bridge between parity checks and the notation of the protocol. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
open DualParityCount (dual I Z P Tr)
variable {B W R : Type} [Field B] [Fintype B] [Fintype W] [CommRing R] [Algebra B R] [Finite R]
  {t : R} {ψ : W → R} {η : R} {U : B → W → B} {d : ℕ} {m : B[X]} {R' : W → B[X]} {S : Finset B}
variable {T : Finset B}
local notation "L" => Fintype.linearCombination B

noncomputable def dl (t : R) (ψ : W → R) (η : R) (φ : Vec B W) : R := dot t ψ φ.2 - aeval t φ.1 * η
lemma dl_smul (f : B[X]) (φ : Vec B W) : dl t ψ η (f • φ) = aeval t f * dl t ψ η φ := by
  simp only [dl, dot, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, map_mul, mul_sub, mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · ring
lemma dl_sub (a b : Vec B W) : dl t ψ η (a - b) = dl t ψ η a - dl t ψ η b := by
  simp only [dl, dot, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib]; ring
lemma del_eq (D : B[X]) : del t ψ η U m S D = dl t ψ η (frac U m S D) := rfl

noncomputable def wd (t : R) (ψ : W → R) (η : R) (U : B → W → B) (m : B[X]) (x : B) : R :=
  m.eval x • qu t ψ η x (U x)
noncomputable def fr (U : B → W → B) (m : B[X]) (S : Finset B) (l : B → B) : Vec B W :=
  (P id S fun x => l x * m.eval x, fun i => P id S fun x => l x * m.eval x * U x i)

lemma qu_mul {x : B} (hx : Free t x) (u : W → B) :
    (algebraMap B R x - t) * qu t ψ η x u = ∑ i, u i • ψ i - η := by
  rw [qu, ← mul_assoc, Ring.mul_inverse_cancel _ hx, one_mul]

lemma P_apply (l : B → B) : P id S l = ∑ s ∈ S, C (l s) * Z id (S.erase s) := rfl
lemma P_congr {l l' : B → B} (h : ∀ x ∈ S, l x = l' x) : P id S l = P id S l' :=
  sum_congr rfl fun x hx => by rw [h x hx]
lemma P_lt (l : B → B) : (P id S l).degree < #S := deg_sum_lt _ fun x hx => by
  have := card_erase_of_mem hx
  have := card_pos.2 ⟨x, hx⟩
  refine (deg_lt_iff _ _).2 (.inr ((natDegree_C_mul_le _ _).trans_lt ?_))
  rw [DualParityCount.Z_deg]; omega
lemma P_dual {l : B → B} (hl : l ∈ dual id d S) : (P id S l).degree < (#S - d : ℕ) :=
  (degree_lt_iff_coeff_zero _ _).2 fun n hn => DualParityCount.P_coeff hl (by omega)
lemma Z_w {x : B} (hx : x ∈ S) : Lagrange.nodalWeight S id x * (Z id (S.erase x)).eval x = 1 := by
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
  exact inv_mul_cancel₀ (DualParityCount.Z_ne (tr S) hx)
lemma P_ev {x : B} (hx : x ∈ S) (l : B → B) : (P id S l).eval x = l x * (Z id (S.erase x)).eval x :=
  DualParityCount.P_eval (x := id) hx l
lemma eq_P {f : B[X]} (hf : f.degree < #S) {r : B → B} (h : ∀ x ∈ S, f.eval x = r x) :
    f = P id S fun x => r x * Lagrange.nodalWeight S id x :=
  eq_of_degrees_lt_of_eval_index_eq S (tr S) hf (P_lt _) fun x hx => by
    rw [id, P_ev hx, mul_assoc, Z_w hx, mul_one, h x hx]
lemma P_inj {l : B → B} (hl : l ∈ dual id d S) (h : P id S l = 0) : l = 0 := funext fun x => by
  by_cases hx : x ∈ S
  · have := P_ev hx l
    rw [h, eval_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (DualParityCount.Z_ne (tr S) hx)
  · exact hl.1 x hx

lemma Z_unit (hS : ∀ x ∈ S, Free t x) : IsUnit (aeval t (Z id S)) := by
  rw [Z, map_prod, IsUnit.prod_iff]
  intro x hx
  simpa using (hS x hx).neg

lemma lag (hS : ∀ x ∈ S, Free t x) (l : B → B) :
    dl t ψ η (fr U m S l) = - (aeval t (Z id S) * ∑ x ∈ S, l x • wd t ψ η U m x) := by
  simp only [dl, dot, fr, P_apply, map_sum, mul_sum, sum_mul]
  rw [sum_comm, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun x hx => ?_
  have := qu_mul (ψ := ψ) (η := η) (hS x hx) (U x)
  simp only [Algebra.smul_def] at this
  rw [DualParityCount.Z_erase hx]
  simp only [map_mul, aeval_C, map_sub, aeval_X, wd, Algebra.smul_def, id]
  rw [sum_congr rfl fun i _ => show _ = (algebraMap B R (l x) * algebraMap B R (m.eval x) *
    aeval t (Z id (S.erase x))) * (algebraMap B R (U x i) * ψ i) by ring, ← mul_sum]
  linear_combination (-(algebraMap B R (l x) * algebraMap B R (m.eval x) * aeval t (Z id (S.erase x)))) * this

lemma frac_eq {D : B[X]} (h : (D * m).degree < #S) :
    frac U m S D = fr U m S fun x => D.eval x * Lagrange.nodalWeight S id x := by
  refine Prod.ext ((eq_P h fun x _ => rfl).trans (P_congr fun x _ => ?_)) (funext fun i =>
    (eq_P (Lagrange.degree_interpolate_lt _ (tr S))
      fun x hx => Lagrange.eval_interpolate_at_node _ (tr S) hx).trans (P_congr fun x _ => ?_))
  · rw [eval_mul]; ring
  · ring

theorem lagrange_identity (hS : ∀ x ∈ S, Free t x) {D : B[X]} (h : (D * m).degree < #S) :
    aeval t (Lagrange.nodal S id) * ∑ x ∈ S, (D.eval x * m.eval x * Lagrange.nodalWeight S id x) •
      qu t ψ η x (U x) = - del t ψ η U m S D := by
  rw [del_eq, frac_eq h, lag hS, neg_neg]
  congr 1
  exact sum_congr rfl fun x _ => by rw [wd, smul_smul, mul_right_comm]

lemma Dm_lt (hm : m.natDegree ≤ d) (hd : d ≤ #S) {D : B[X]} (h : D.degree < (#S - d : ℕ)) :
    (D * m).degree < #S := by rw [mul_comm]; exact deg_mul_lt hm h (by omega)

lemma frac_P (hm : m.natDegree ≤ d) (hd : d ≤ #S) {l : B → B} (hl : l ∈ dual id d S) :
    frac U m S (P id S l) = fr U m S l := by
  rw [frac_eq (Dm_lt hm hd (P_dual hl))]
  have : ∀ x ∈ S, (P id S l).eval x * Lagrange.nodalWeight S id x = l x := fun x hx => by
    rw [P_ev hx, mul_assoc, mul_comm _ (Lagrange.nodalWeight _ _ _), Z_w hx, mul_one]
  exact Prod.ext (P_congr fun x hx => by simp only [this x hx]) (funext fun i => P_congr fun x hx => by simp only [this x hx])

lemma map_P (hd : d ≤ #S) : (dual id d S).map (P id S) = degreeLT B (#S - d) := by
  have : FiniteDimensional B (degreeLT B (#S - d)) := (degreeLTEquiv B _).symm.finiteDimensional
  refine Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨l, hl, rfl⟩; exact mem_degreeLT.2 (P_dual hl)) ?_
  have h := DualParityCount.rank_null (P id S) (dual id d S)
  rw [show dual id d S ⊓ LinearMap.ker (P id S) = ⊥ from
    eq_bot_iff.2 fun l hl => P_inj hl.1 hl.2, finrank_bot] at h
  have := DualParityCount.dual_ge (x := id) (κ := d) (S := S) (m := #S - d) (by omega)
  rw [(degreeLTEquiv B _).finrank_eq, finrank_fin_fun]; omega

lemma ex_P (hd : d ≤ #S) {D : B[X]} (h : D.degree < (#S - d : ℕ)) : ∃ l ∈ dual id d S, P id S l = D :=
  (map_P hd).ge (mem_degreeLT.2 h)

lemma lag' (hS : ∀ x ∈ S, Free t x) {l : B → B} (hl : l ∈ dual id d S) :
    dl t ψ η (fr U m S l) = - (aeval t (Z id S) * L (wd t ψ η U m) l) := by
  rw [lag hS, Fintype.linearCombination_apply, sum_subset (subset_univ S) fun x _ hx => by simp [hl.1 x hx]]

lemma ker_iff (hS : ∀ x ∈ S, Free t x) {l : B → B} (hl : l ∈ dual id d S) :
    dl t ψ η (fr U m S l) = 0 ↔ L (wd t ψ η U m) l = 0 := by
  rw [lag' hS hl, neg_eq_zero, (Z_unit hS).mul_right_eq_zero]

lemma cost_eq (hS : ∀ x ∈ S, Free t x) (hm : m.natDegree ≤ d) (hd : d ≤ #S) :
    cost t ψ η U d m S = rk d (wd t ψ η U m) S := by
  have e : (degreeLT B (#S - d)).map (del t ψ η U m S) =
      (I id d (wd t ψ η U m) S).map (LinearMap.mulLeft B (- aeval t (Z id S))) := by
    rw [← map_P hd, I, ← Submodule.map_comp, ← Submodule.map_comp]
    ext a
    simp only [Submodule.mem_map]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    rw [LinearMap.comp_apply, del_eq, frac_P hm hd hl, lag' hS hl]; simp
  rw [cost, e, rk]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (fun a b h => (Z_unit hS).neg.mul_left_cancel h) _)).symm

noncomputable def of (U : B → W → B) (R' : W → B[X]) (x : B) : B := ∑ i, (R' i).eval x * U x i
lemma passes_iff {π : R →ₗ[B] B} : Passes t ψ η U d m R' π S ↔
    (∀ x ∈ S, Free t x) ∧ Pass d (wd t ψ η U m) (of U R') π S := by
  simp only [Passes, Pass, Agrees, wd, of, map_smul, smul_eq_mul]
  exact ⟨fun ⟨z, a, b⟩ => ⟨fun x h => (b x h).1, z, a, fun x h => (b x h).2⟩,
    fun ⟨c, z, a, b⟩ => ⟨z, a, fun x h => ⟨c x h, b x h⟩⟩⟩

theorem set_pass_chance (hm : m.natDegree ≤ d) (hd : d ≤ #S) :
    Pr (fun π : R →ₗ[B] B => Passes t ψ η U d m R' π S) ≤ 1 / (Fintype.card B : ℝ) ^ cost t ψ η U d m S := by
  by_cases hS : ∀ x ∈ S, Free t x
  · exact (Pr_mono fun π h => (passes_iff.1 h).2).trans (Pr_pass (cost_eq hS hm hd).le)
  · rw [Pr_false fun π h => hS (passes_iff.1 h).1]; positivity

theorem low_cost_subset (hS : ∀ x ∈ S, Free t x) (hm : m.natDegree ≤ d) {S₀ : Finset B} (h : S₀ ⊆ S) (hd : #S₀ = d)
    {ν : ℕ} (hν : ν ≤ cost t ψ η U d m S) : ∃ T ⊆ S, S₀ ⊆ T ∧ #T = d + ν ∧ cost t ψ η U d m T = ν := by
  rw [cost_eq hS hm (hd ▸ card_le_card h)] at hν
  obtain ⟨T, a, b, c, e⟩ := base h hd hν
  exact ⟨T, a, b, c, (cost_eq (fun x hx => hS x (a hx)) hm (by omega)).trans e⟩

theorem high_cost_chance (hm : m.natDegree ≤ d) (Dom : Finset B) {As ρ : ℕ} (h : d + ρ ≤ As) :
    Pr (fun π : R →ₗ[B] B => ∃ S ⊆ Dom, #S = As ∧ ρ ≤ cost t ψ η U d m S ∧ Passes t ψ η U d m R' π S) ≤
      bb #Dom d As ρ / (Fintype.card B : ℝ) ^ ρ :=
  (Pr_mono fun π ⟨S, a, b, c, e⟩ => ⟨S, a, b, c.trans (cost_eq (passes_iff.1 e).1 hm (by omega)).le,
    (passes_iff.1 e).2⟩).trans (high Dom h)

lemma cost_mono (hS : ∀ x ∈ S, Free t x) (hm : m.natDegree ≤ d) (h : T ⊆ S) (hd : d ≤ #T) :
    cost t ψ η U d m T ≤ cost t ψ η U d m S := by
  rw [cost_eq hS hm (hd.trans (card_le_card h)), cost_eq (fun x hx => hS x (h hx)) hm hd]
  exact rk_mono h

lemma fr_sub (h : T ⊆ S) {l : B → B} (hl : l ∈ dual id d T) : fr U m S l = Z id (S \ T) • fr U m T l :=
  Prod.ext (DualParityCount.P_sub h fun x hx => by simp [hl.1 x hx])
    (funext fun i => DualParityCount.P_sub h fun x hx => by simp [hl.1 x hx])
end ClaimLayer.LayerProofs
