import Construction
import Runs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
/- Theorem 1. -/
open Finset AlternatingMap
namespace Masks

variable {K : Type} [Field K] {N : ℕ}

theorem sum_apply' {n k : ℕ} {ι : Type} (s : Finset ι) (f : ι → Form K n k) (v) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [sum_cons, sum_cons, AlternatingMap.add_apply, ih]

/-- A wedge, with its first argument set apart. -/
theorem wedge_cons {n k : ℕ} (B : (Fin n → K) →ₗ[K] Form K n k) (a : Fin n → K) (u : Fin k → Fin n → K) :
    alternatizeUncurryFin B (Matrix.vecCons a u) = B a u +
      ∑ j : Fin k, (-1) ^ ((j : ℕ) + 1) • B (u j) (Fin.removeNth j.succ (Matrix.vecCons a u)) := by
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  simp [Matrix.vecCons]

/-! The determinants of the sets span the forms. -/

theorem det_emb {g : ℕ} (G G' : Sets N g) :
    det (K := K) G (fun a => Pi.single (G'.1.orderEmbOfFin G'.2 a) 1) = if G = G' then 1 else 0 := by
  split_ifs with h
  · subst h
    change Matrix.det (Matrix.of fun a b => (Pi.single (G.1.orderEmbOfFin G.2 a) 1 : Fin N → K)
      (G.1.orderEmbOfFin G.2 b)) = 1
    convert Matrix.det_one (R := K) (n := Fin g) using 2
    ext a b
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  · have : ¬ G'.1 ⊆ G.1 := fun s => h (Subtype.ext (eq_of_subset_of_card_le s (by rw [G.2, G'.2])).symm)
    obtain ⟨i, hi, hi'⟩ := not_subset.mp this
    obtain ⟨a, rfl⟩ : i ∈ Set.range (G'.1.orderEmbOfFin G'.2) := by rw [range_orderEmbOfFin]; exact hi
    exact det_single_of_notMem G _ a _ hi' rfl

theorem maskForm_coords {g : ℕ} (W : Form K N g) :
    maskForm (fun G => W fun a => Pi.single (G.1.orderEmbOfFin G.2 a) 1) = W := by
  refine (Pi.basisFun K (Fin N)).ext_alternating fun v hv => ?_
  let G : Sets N g := ⟨univ.image v, by rw [card_image_of_injective _ hv]; simp⟩
  have ex : ∀ a, ∃ b, G.1.orderEmbOfFin G.2 b = v a := fun a => by
    have : v a ∈ Set.range (G.1.orderEmbOfFin G.2) := by rw [range_orderEmbOfFin]; simp [G]
    exact this
  choose σ hσ using ex
  have inj : Function.Injective σ := fun a b h => hv (by rw [← hσ, ← hσ, h])
  have e : (fun a => Pi.basisFun K (Fin N) (v a)) =
      (fun a => (Pi.single (G.1.orderEmbOfFin G.2 a) 1 : Fin N → K)) ∘
        Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj) := by
    funext a; simp [hσ]
  rw [e, AlternatingMap.map_perm, AlternatingMap.map_perm, maskForm_apply]
  simp [det_emb]

theorem exists_masks {g : ℕ} (W : Form K N (g + 1)) :
    ∃ s, maskForm s = W ∧ ∀ c, W.curryLeft (Pi.single c 1) = 0 → ∀ G : Sets N (g + 1), c ∈ G.1 → s G = 0 := by
  refine ⟨_, maskForm_coords W, fun c hc G hG => ?_⟩
  obtain ⟨a, rfl⟩ : c ∈ Set.range (G.1.orderEmbOfFin G.2) := by rw [range_orderEmbOfFin]; exact hG
  rw [← Fin.insertNth_self_removeNth a (fun a => (Pi.single (G.1.orderEmbOfFin G.2 a) 1 : Fin N → K)),
    map_insertNth, ← curryLeft_apply_apply, hc]
  simp

/-! Interpolation. -/

theorem eval_ofFn [DecidableEq K] {n : ℕ} (a : Fin n → K) (y : K) : eval a y = (Polynomial.ofFn n a).eval y := by
  have := eval_coeff (F := K) _ (Polynomial.ofFn_degree_lt a) 1 y
  simp only [smul_eq_mul, mul_one] at this
  rw [← this]
  congr 1; funext d; rw [Polynomial.ofFn_coeff_eq_val_of_lt _ d.2]

/-- A left inverse of `values` that reads only the points of `U`. -/
theorem exists_reader {x : Fin N → K} (inj : Function.Injective x) (n : ℕ) (U : Finset (Fin N)) (hU : #U = n) :
    ∃ r : (Fin N → K) →ₗ[K] (Fin n → K), (∀ a, r (values x n a) = a) ∧ ∀ j ∉ U, r (Pi.single j 1) = 0 := by
  classical
  refine ⟨Polynomial.toFn n ∘ₗ Lagrange.interpolate U x, fun a => ?_, fun j hj => ?_⟩
  · have := Lagrange.eq_interpolate (s := U) inj.injOn (f := Polynomial.ofFn n a)
      (hU ▸ Polynomial.ofFn_degree_lt a)
    have e : values x n a = fun i => (Polynomial.ofFn n a).eval (x i) := funext fun i => eval_ofFn a _
    rw [LinearMap.comp_apply, e, ← this, Polynomial.toFn_comp_ofFn_eq_id]
  · rw [LinearMap.comp_apply, Lagrange.interpolate_apply, sum_eq_zero, _root_.map_zero]
    intro i hi
    rw [Pi.single_eq_of_ne (by rintro rfl; exact hj hi)]; simp

theorem weight_pow {x : Fin N → K} (inj : Function.Injective x) (j : ℕ) (hj : j < N) :
    ∑ i, weight x i * x i ^ j = 0 ^ j := by
  have := Lagrange.eq_interpolate (s := univ) inj.injOn (f := Polynomial.X ^ j)
    (by rw [Polynomial.degree_X_pow]; simpa using hj)
  have := congrArg (Polynomial.eval 0) this
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at this
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at this
  rw [this]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem weight_mul {F : Type} [AddCommGroup F] [Module K F] {x : Fin N → K} (inj : Function.Injective x)
    {e t : ℕ} (hN : N = t + e) (a : Fin (e + 1) → K) (f : Fin t → F) :
    ∑ i, eval a (x i) • weight x i • eval f (x i) = eval a (0 : K) • eval f (0 : K) := by
  simp only [eval, smul_sum, smul_smul, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_smul]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have := weight_pow inj (c + d) (by omega)
  simp only [pow_add] at this
  calc _ = a c * ∑ i, weight x i * (x i ^ (c : ℕ) * x i ^ (d : ℕ)) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [this]; ring

/-- Masks that put `z j` on member `j`'s answer (for `j ∉ U`, or when `∑ i, eval a (x i) • z i = 0` for all `a`) and avoid the sets that contain a member outside `U` whose `z` is zero. -/
theorem absorb {x : Fin N → K} (inj : Function.Injective x) (e k : ℕ) (U : Finset (Fin N)) (hU : #U = e + 1)
    (z : Fin N → Form K (e + 1) (k + 1)) : ∃ s : Sets N (k + 2) → K,
      (∀ c ∉ U, z c = 0 → ∀ G : Sets N (k + 2), c ∈ G.1 → s G = 0) ∧
      ∀ j, (j ∉ U ∨ ∀ a : Fin (e + 1) → K, ∑ i, eval a (x i) • z i = 0) → maskOf x e k j s = z j := by
  obtain ⟨r, r1, r2⟩ := exists_reader inj (e + 1) U hU
  let B : (Fin N → K) →ₗ[K] Form K N (k + 1) :=
    ∑ i, (LinearMap.proj i).smulRight ((z i).compLinearMap r)
  have hB : ∀ v u, B v u = (∑ i, v i • z i) (fun a => r (u a)) := by
    intro v u; simp [B, sum_apply']
  have single : ∀ j u, B (Pi.single j 1) u = z j (fun a => r (u a)) := by
    intro j u; rw [hB]; simp [Pi.single_apply, ite_smul]
  have out : ∀ j ∉ U, ∀ u, alternatizeUncurryFin B (Matrix.vecCons (Pi.single j 1) u) = z j (fun a => r (u a)) := by
    intro j hj u
    rw [wedge_cons, single, sum_eq_zero, add_zero]
    intro m _
    rw [hB, AlternatingMap.map_coord_zero _ 0, smul_zero]
    simp [Fin.removeNth_apply, r2 j hj]
  obtain ⟨s, s1, s2⟩ := exists_masks (alternatizeUncurryFin B)
  refine ⟨s, fun c hc hz => s2 c (by ext u; simp [out c hc, hz]), fun j hj => ?_⟩
  ext u
  change maskForm s (Matrix.vecCons _ fun a => values x _ (u a)) = _
  rw [s1]
  rcases hj with hj | hj
  · simp [out j hj, r1]
  · rw [wedge_cons, single, sum_eq_zero, add_zero]
    · simp [r1]
    · intro m _
      rw [hB]
      have := hj (u m)
      simp only [values, LinearMap.coe_mk, AddHom.coe_mk, this]
      simp

section
variable {x : Fin N → K} (inj : Function.Injective x) (ne : ∀ i, x i ≠ 0) {e t : ℕ} (k : ℕ) (Ctx : Type)

theorem absorbs (hN : N = t + e) : (blind x inj ne e k Ctx).Absorbs t := by
  intro τ g hC hc hq
  have pick : ∀ S : Finset (Fin N), #S < t → ∃ U, Disjoint U S ∧ #U = e + 1 := by
    intro S hS
    obtain ⟨U, h1, h2⟩ := exists_subset_card_eq (s := Sᶜ) (n := e + 1) (by rw [card_compl]; simp; omega)
    exact ⟨U, disjoint_left.mpr fun i hi => mem_compl.mp (h1 hi), h2⟩
  have : ∀ m, ∃ s : Sets N (k + 2) → K, (∀ c ∈ corrupted τ, ∀ G : Sets N (k + 2), c ∈ G.1 → s G = 0) ∧
      ∀ j ∈ asked τ m, maskOf x e k j s = -(weight x j • topWedge e k (eval g (x j))) := by
    intro m
    have zero : ∀ c ∈ corrupted τ, -(weight x c • topWedge e k (eval g (x c))) = 0 := fun c h => by
      have : eval g (x c) = 0 := hc c h
      simp [this]
    by_cases h : t ≤ #(asked τ m ∪ corrupted τ)
    · obtain ⟨U, u1, u2⟩ := pick _ hC
      obtain ⟨s, s1, s2⟩ := absorb inj e k U u2 fun j => -(weight x j • topWedge e k (eval g (x j)))
      refine ⟨s, fun c h => s1 c (disjoint_right.mp u1 h) (zero c h), fun j _ => s2 j (Or.inr fun a => ?_)⟩
      have := congrArg (topWedge e k) (weight_mul inj hN a g)
      rw [hq ⟨m, h⟩] at this
      simpa [map_sum] using this
    · obtain ⟨U, u1, u2⟩ := pick _ (not_le.mp h)
      obtain ⟨s, s1, s2⟩ := absorb inj e k U u2 fun j => -(weight x j • topWedge e k (eval g (x j)))
      exact ⟨s, fun c h => s1 c (disjoint_right.mp u1 (mem_union_right _ h)) (zero c h),
        fun j hj => s2 j (Or.inl (disjoint_right.mp u1 (mem_union_left _ hj)))⟩
  choose s s1 s2 using this
  refine ⟨s, fun m i hi => ?_, fun i hi => ⟨hc i hi, fun m G hG => s1 m i hi G hG⟩⟩
  change weight x i • topWedge e k (eval g (x i)) + maskOf x e k i (s m) = 0
  rw [s2 m i hi, add_neg_cancel]

theorem blind_open (hN : N = t + e) : (blind x inj ne e k Ctx).Open t := by
  intro m Q hQ
  let p : Polynomial K := Lagrange.nodal Qᶜ x
  have hc : #Qᶜ = e := by rw [card_compl]; simp; omega
  have dp : p.degree = e := by rw [Lagrange.degree_nodal, hc]
  let a : Fin (e + 1) → K := fun d => p.coeff d
  have ev : ∀ y, eval a y = p.eval y := fun y => by
    simpa using eval_coeff (F := K) (t := e + 1) p (by rw [dp]; exact_mod_cast Nat.lt_succ_self e) 1 y
  have top : a (Fin.last e) = 1 := by
    have := (Lagrange.nodal_monic (s := Qᶜ) (v := x)).coeff_natDegree
    rwa [Lagrange.natDegree_nodal, hc] at this
  have p0 : eval a (0 : K) ≠ 0 := by
    rw [ev]; exact Lagrange.eval_nodal_not_at_node fun i _ => (ne i).symm
  let lift : (Fin e → K) →ₗ[K] (Fin (e + 1) → K) :=
    LinearMap.pi fun d => Fin.lastCases 0 (fun j => LinearMap.proj j) d
  let β : Form K (e + 1) (k + 1) →ₗ[K] Form K e k :=
    { toFun := fun y => (y.curryLeft a).compLinearMap lift
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have β1 : ∀ ω, β (topWedge e k ω) = ω := by
    intro ω; ext u
    change alternatizeUncurryFin _ (Matrix.vecCons a fun j => lift (u j)) = _
    rw [wedge_cons]
    simp [top, lift]
    congr 1; funext j d; simp [LinearMap.funLeft_apply]
  have β2 : ∀ w, ∑ i, eval a (x i) • β (maskOf x e k i w) = 0 := by
    intro w; ext u
    have : values x (e + 1) a = ∑ i, eval a (x i) • (Pi.single i 1 : Fin N → K) := pi_eq_sum_univ' _
    have h0 := congrArg (fun φ => φ fun j => values x (e + 1) (lift (u j)))
      (curryLeft_same (maskForm w) (values x (e + 1) a))
    nth_rewrite 1 [this] at h0
    rw [map_sum, curryLeft_apply_apply, sum_apply'] at h0
    rw [sum_apply']
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h0
    rw [map_smul]
    simp only [AlternatingMap.smul_apply]
    congr 1
    change (maskForm w).curryLeft _ _ = _
    congr 1; funext j; cases j using Fin.cases <;> simp
  refine ⟨fun i => ((eval a (0 : K))⁻¹ * eval a (x i)) • β, fun f w => ?_⟩
  rw [sum_subset (subset_univ Q) fun i _ hi => by
    have : eval a (x i) = 0 := by rw [ev]; exact Lagrange.eval_nodal_at_node (mem_compl.mpr hi)
    simp [this]]
  change ∑ i, ((eval a (0 : K))⁻¹ * eval a (x i)) •
    β (weight x i • topWedge e k (eval f (x i)) + maskOf x e k i (w m)) = _
  simp only [map_add, map_smul, β1, mul_smul, ← smul_sum, smul_add, sum_add_distrib, β2, weight_mul inj hN]
  rw [smul_smul, inv_mul_cancel₀ p0]; simp

/-- Theorem 1: Open, Hide and Only against adaptive adversaries with fewer than `t + 1` corruptions,
for threshold `t + 1` and `e` absent members. -/
theorem ideal_masks (hN : N = t + 1 + e) :
    (blind x inj ne e k Ctx).Open (t + 1) ∧ (blind x inj ne e k Ctx).Hide (t + 1) t ∧
      (blind x inj ne e k Ctx).Only (t + 1) t :=
  ⟨blind_open inj ne k Ctx hN, (absorbs inj ne k Ctx hN).hide, (absorbs inj ne k Ctx hN).only⟩
end

theorem finrank_form (n k : ℕ) : Module.finrank K (Form K n k) = n.choose k := by
  rw [(exteriorPower.alternatingMapLinearEquiv (R := K) (n := k) (M := Fin n → K) (N := K)).finrank_eq]
  exact Subspace.dual_finrank_eq.trans (by simp)

/-- The rate: `o / L = (e + 1) / (g - 1)`, with `L = C(e, g - 2)`. -/
theorem rate (e k : ℕ) : Module.finrank K (Form K e k) = e.choose k ∧
    Module.finrank K (Form K e k) * (e + 1) = (k + 1) * Module.finrank K (Form K (e + 1) (k + 1)) := by
  simp only [finrank_form, true_and]
  rw [mul_comm, Nat.add_one_mul_choose_eq, mul_comm]

end Masks
#print axioms Masks.ideal_masks
#print axioms Masks.rate
