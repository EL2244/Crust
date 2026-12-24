import LayoutProtocol.SimulatorCoins
import LayoutProtocol.HonestLayout
/-! Fixing Q, fixing P, and the linear part. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs

lemma blocks {K : Type} [Field K] : ∀ (n : ℕ) (ρ : K[X]), ρ.degree < (5 * n : ℕ) →
    ∃ p : ℕ → K[X], (∀ d, (p d).degree < (5 : ℕ)) ∧ ρ = ∑ d ∈ range n, X ^ (5 * d) * p d
  | 0, ρ, h => ⟨0, fun _ => (deg_lt_iff _ _).2 (.inl rfl), by simpa using (deg_lt_iff _ _).1 h⟩
  | n + 1, ρ, h => by
    obtain ⟨h1, h2⟩ := step_down (monic_X_pow 5) (natDegree_X_pow 5) h
    obtain ⟨p, p1, p2⟩ := blocks n _ h1
    refine ⟨fun d => Nat.casesOn d (ρ %ₘ X ^ 5) p, fun d => by cases d; exacts [h2, p1 _], ?_⟩
    rw [sum_range_succ']
    simp only [mul_add, pow_add, mul_one, mul_zero, pow_zero, one_mul, mul_assoc, mul_left_comm _ (X ^ 5 : K[X]),
      ← mul_sum, ← p2]
    rw [add_comm]
    exact (modByMonic_add_div ρ _).symm

lemma wide_span {F K Bx ι : Type} [Field F] [Field K] [Algebra F K] [Fintype Bx] (ζ : Basis Bx F K) (t : Finset ι)
    (c : ι → K) (p : ι → F[X]) : ∑ b, ζ b • (∑ d ∈ t, ζ.repr (c d) b • p d).map (algebraMap F K) =
      ∑ d ∈ t, c d • (p d).map (algebraMap F K) := by
  simp only [Polynomial.map_sum, Polynomial.map_smul, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_smul]
  congr 1
  conv_rhs => rw [← ζ.sum_repr (c d)]
  exact sum_congr rfl fun b _ => by rw [Algebra.smul_def, mul_comm]

variable {F B K W L G V J I V' N N' Sy Bx E : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype Sy] [Fintype Bx] [Fintype E] {s dd dl μ k₀ t' : ℕ}
variable {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {a : Arith K W J I V' N N' Sy Bx dl}
  (P : Plan x y a E t')

lemma sum_Lg (a : Arith K W J I V' N N' Sy Bx dl) (i : Fin 3) : ∑ z ∈ a.D i, a.Lg i (a.o i) z = 1 := by
  rw [sum_congr rfl fun z hz => Lg_eq a (a.ho i) hz]; simp [a.ho i]

/-- Ψ takes any π_i that vanish at r_i, with v_0 fixed -/
lemma fixQ (r : K × K × K) (π : Fin 3 → K[X]) (h1 : ∀ i, (π i).natDegree ≤ 5 * (#(a.D i) - 1))
    (h2 : ∀ i, (π i).eval (co r i) = 0) :
    ∃ g, (∑ i, ∑ z ∈ a.D i, (π i).eval z = 0 → g ∈ C0 P) ∧ ((∀ i, (g i).degree < (μ * k₀ : ℕ)) ∧
      (∀ i, P.kind i ≠ .wide → P.kind i ≠ .prime → g i = 0) ∧ SUM y a g = ∑ i, ∑ z ∈ a.D i, (π i).eval z) ∧
      (∀ Z, CB y (a.γ Z) g = 0) ∧ CB y (a.γ0 r) g = 0 ∧ ∀ u v w, a.Ψ (u, v, w) (CB y (a.γ0 (u, v, w)) g) =
      a.Lg 1 (a.o 1) v * a.Lg 2 (a.o 2) w * (π 0).eval u + a.Lg 0 (a.o 0) u * a.Lg 2 (a.o 2) w * (π 1).eval v +
        a.Lg 0 (a.o 0) u * a.Lg 1 (a.o 1) v * (π 2).eval w := by
  choose p p1 p2 using fun i => blocks (#(a.D i) - 1) (π i /ₘ (X - C (co r i))) (nat_lt (by
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
    have := h1 i; have := a.three i; omega))
  let χ : Fin 3 → ℕ → K[X] := fun i d => (X - C (co r i)) * p i d
  let vv : Fin 3 → ℕ → Bx → F[X] := fun i e b => ∑ d ∈ range (#(a.D i) - 1), P.ζ.repr ((χ i d).coeff e) b • P.bs i d
  have vm : ∀ i e b, vv i e b ∈ P.range i := fun i e b => Submodule.sum_mem _ fun d hd =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, mem_range.1 hd, rfl⟩)
  have vd : ∀ i e b, (vv i e b).degree < k₀ := fun i e b => deg_sum_lt _ fun d hd =>
    (degree_smul_le _ _).trans_lt (P.bs_deg i d (mem_range.1 hd))
  obtain ⟨g, g1, g2, g3, g4⟩ := ex_rows P
    (fun q => q.1.elim 0 fun q' => q'.elim (∑ i, vv i 0 q.2) fun q'' => vv q''.1 (q''.2 + 1) q.2) fun q => by
      rcases q with ⟨_ | _ | q, b⟩
      · simp
      · exact deg_sum_lt univ fun i _ => vd i 0 b
      · exact vd _ _ _
  have gN : ∀ b, y.cmp (g (a.wN b).1) (a.wN b).2 = 0 := fun b => g2 (none, b)
  have g0 : ∀ b, y.cmp (g (a.wQ0 b).1) (a.wQ0 b).2 = ∑ i, vv i 0 b := fun b => g2 (some none, b)
  have gQ : ∀ i e b, y.cmp (g (a.wQ i e b).1) (a.wQ i e b).2 = vv i (e + 1) b := fun i e b => g2 (some (some (i, e)), b)
  have c : ∀ i, P.kind i = .cell → g i = 0 := fun i h => g4 i (by simp [h]) (by simp [h])
  have eN : CB y (a.γw a.wN) g = 0 := by simp [CB_γw, gN]
  have e0 : ∀ Z, CB y (a.γ0 Z) g =
      ∑ i, ∑ d ∈ range (#(a.D i) - 1), (χ i d).eval (co Z i) • (P.bs i d).map (algebraMap F K) := fun Z => by
    simp only [γ0_split, CB_γw, g0, gQ, P.hζ, Polynomial.map_sum (s := (univ : Finset (Fin 3))),
      smul_sum (s := (univ : Finset (Fin 3)))]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [vv, wide_span, smul_sum (s := range _), smul_smul]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_smul, ← add_smul]
    congr 1
    have : (χ i d).natDegree < 6 := by
      rcases (deg_lt_iff _ _).1 (deg_mul_lt (m := 6) (natDegree_X_sub_C_le (co r i)) (p1 i d) le_rfl) with h | h
      · simp [χ, h]
      · exact h
    rw [eval_eq_sum_range' this, sum_range_succ', Fin.sum_univ_eq_sum_range
      (fun e => co Z i ^ (e + 1) * (χ i d).coeff (e + 1)), add_comm]
    simp [mul_comm]
  have eΨ : ∀ u v w, a.Ψ (u, v, w) (CB y (a.γ0 (u, v, w)) g) =
      a.Lg 1 (a.o 1) v * a.Lg 2 (a.o 2) w * (π 0).eval u + a.Lg 0 (a.o 0) u * a.Lg 2 (a.o 2) w * (π 1).eval v +
        a.Lg 0 (a.o 0) u * a.Lg 1 (a.o 1) v * (π 2).eval w := fun u v w => by
    have : ∀ Z i, ∑ d ∈ range (#(a.D i) - 1), co Z i ^ (5 * d) * a.ent0 i d (CB y (a.γ0 Z) g) =
        (π i).eval (co Z i) := fun Z i => by
      rw [← mul_divByMonic_eq_iff_isRoot.2 (h2 i), p2 i, mul_sum, eval_finsetSum]
      refine sum_congr rfl fun d hd => ?_
      rw [e0, map_sum, sum_eq_single i (fun i' _ h => by
        rw [map_sum]
        exact sum_eq_zero fun d' hd' => by
          simp [P.bs_dual i d (mem_range.1 hd) i' d' (mem_range.1 hd'), h]) (by simp), map_sum,
        sum_congr rfl fun d' hd' => by rw [map_smul, P.bs_dual i d (mem_range.1 hd) i d' (mem_range.1 hd')]]
      simp [hd, χ, - mem_range]; ring
    simp only [Arith.Ψ, this, Fin.sum_univ_three, show (univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
      show (univ : Finset (Fin 3)).erase 1 = {0, 2} by decide, show (univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
    rw [prod_pair (by decide), prod_pair (by decide), prod_pair (by decide)]
    rfl
  have eS : SUM y a g = ∑ i, ∑ z ∈ a.D i, (π i).eval z := by
    simp only [SUM_eq, ← CB_γ0, sum_product, eΨ, sum_add_distrib, ← sum_mul, ← mul_sum, sum_Lg, Fin.sum_univ_three,
      mul_one, one_mul]
  exact ⟨g, fun h3 => (mem_C0 P).2 ⟨⟨g1, fun i j h => by simp [c i h, cmp_zero],
    fun i h => g4 i (by simp [h]) (by simp [h]), fun i j _ _ => g3 i j,
    fun b => g0 b ▸ Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (vm i 0 b),
    fun i e b => gQ i e b ▸ vm _ _ _, by rw [← SUM_eq, eS, h3]⟩, by simp [eN]⟩, ⟨g1, g4, eS⟩, fun Z => by rw [no_cells P c, eN, smul_zero],
    by simp [e0, χ], eΨ⟩

lemma γw_zero {q : Option (Option (Fin 3 × Fin 5))} {p : Bx → W × J} (hp : ∀ b, p b = a.slot (q, b)) {i : W} {j : J}
    (h : ∀ b, a.slot (q, b) ≠ (i, j)) : a.γw p i j = 0 :=
  sum_eq_zero fun b _ => if_neg (hp b ▸ h b)

/-- the weights on a row with no cells and no wide rows but N_0 -/
lemma γ_row (r : K × K × K) (ξ : K) {i : W} (h1 : P.kind i ≠ .cell) (h2 : P.kind i ≠ .wide) (j : J) :
    (a.γ r + ξ • a.γ0 r) i j = if a.wN P.b₀ = (i, j) then a.Lg 2 a.ν (co r 2) * P.ζ P.b₀ else 0 := by
  have z : ∀ q ≠ (none, P.b₀), a.slot q ≠ (i, j) := fun q hq e => h2 (by simpa [e] using P.wide q hq)
  have e0 : a.γ0 r i j = 0 := by
    rw [Arith.γ0, γw_zero (p := a.wQ0) (q := some none) (fun _ => rfl) fun b => z _ (by simp), zero_add]
    exact sum_eq_zero fun i' _ => sum_eq_zero fun e _ => by
      rw [γw_zero (p := a.wQ i' e) (q := some (some (i', e))) (fun _ => rfl) fun b => z _ (by simp), mul_zero]
  simp only [Pi.add_apply, Pi.smul_apply, e0, smul_zero, add_zero, Arith.γ, Arith.γw]
  rw [sum_eq_zero fun p _ => if_neg fun e => h1 (P.cells p _ e), zero_add,
    sum_eq_single P.b₀ (fun b _ hb => if_neg (show ¬ a.wN b = _ from z (none, b) (by simpa using hb))) (by simp), P.hζ]
  simp

lemma small_root (θ : Theta F K) {g : F[X]} (h : g.degree < finrank F K) (e : aeval θ.1 g = 0) : g = 0 :=
  eq_zero_of_dvd_of_degree_lt (minpoly.dvd F _ e) (by
    have : Module.Finite F K := Module.Finite.of_finite
    rwa [degree_eq_natDegree (minpoly.ne_zero_of_finite F θ.1), θ.2])
lemma rep_zero (θ : Theta F K) : rep F θ.1 (0 : K) = 0 :=
  (rep_deg (F := F) θ.1 0).elim (fun h => small_root θ h (rep_val θ 0)) id

lemma fixP (hμ : 1 ≤ μ) (hg : 2 ≤ finrank B K) (θ : Theta F K) {γ : K} (hγ : γ ≠ 0) {T : Finset B}
    (hT : Set.InjOn (fun z : B => aeval z y.σ) T) (t2 : #T + finrank F K ≤ k₀) {H : B[X]}
    (hH : aeval θ.1 (y.rd H) = 0) (v : B → B) :
    ∃ g : B[X], g.degree < (μ * k₀ : ℕ) ∧ y.cmp g (a.wN P.b₀).2 = 0 ∧ (∀ z ∈ T, g.eval z = v z) ∧
      y.m θ.1 ∣ H - y.β (a.wN P.b₀).2 * y.lift (rep F θ.1 γ) * g := by
  have hm := theta_mult (K := K) y hμ
  rw [finrank_mul_finrank] at hm
  obtain ⟨c, hc⟩ : ∃ c, y.β (a.wN P.b₀).2 = C c := ⟨_, eq_C_of_natDegree_eq_zero P.top⟩
  have c0 : c ≠ 0 := fun e => by simpa [Layout.cmp, hc, e] using P.dual (a.wN P.b₀).2 (a.wN P.b₀).2
  have cc : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ c0, C_1]
  set h := y.lift (rep F θ.1 γ⁻¹) * (C c⁻¹ * H) with hh
  have e := modByMonic_add_div h (y.m θ.1)
  have d1 : (h %ₘ y.m θ.1).degree < (μ * finrank F K : ℕ) := by
    have := degree_modByMonic_lt h (hm.monic θ)
    rwa [degree_eq_natDegree (hm.monic θ).ne_zero, hm.deg, mul_comm] at this
  obtain ⟨g, g1, g2, g3⟩ := phase0 P hμ hT fun z => (v z - (h %ₘ y.m θ.1).eval z) / (y.m θ.1).eval z
  refine ⟨h %ₘ y.m θ.1 + y.m θ.1 * g, deg_add_lt (deg_lt_mono d1 (Nat.mul_le_mul_left _ (by omega)))
    (deg_mul_lt (hm.deg θ).le g1 (by nlinarith)), ?_, fun z hz => ?_, ?_⟩
  · rw [cmp_add, Layout.m, cmp_lift, g3 (a.wN P.b₀).2 (P.phase (none, P.b₀)), mul_zero, add_zero]
    refine small_root θ (y.cmp_deg _ _ _ d1) ?_
    have := congrArg (fun f => aeval θ.1 (y.cmp f (a.wN P.b₀).2)) e
    simp only [cmp_add, Layout.m, cmp_lift, map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at this
    rw [this, hh, cmp_lift, Layout.cmp, hc, ← mul_assoc (C c), cc, one_mul, map_mul, hH, mul_zero]
  · rw [eval_add, eval_mul, g2 z hz, mul_div_cancel₀ _ (no_root hm hg θ z)]; ring
  · obtain ⟨q, hq⟩ : minpoly F θ.1 ∣ 1 - rep F θ.1 γ * rep F θ.1 γ⁻¹ := minpoly.dvd F _ (by
      simp [rep_val, hγ])
    have := congrArg y.lift hq
    simp only [lift_eq, map_sub, map_mul, map_one] at this
    simp only [← lift_eq] at this
    refine ⟨y.lift q * H + C c * y.lift (rep F θ.1 γ) * (h /ₘ y.m θ.1 - g), ?_⟩
    rw [hc]
    unfold Layout.m at e ⊢
    linear_combination H * this - C c * y.lift (rep F θ.1 γ) * (e + hh) -
      y.lift (rep F θ.1 γ) * y.lift (rep F θ.1 γ⁻¹) * H * cc
end ClaimLayer.LayerProofs
