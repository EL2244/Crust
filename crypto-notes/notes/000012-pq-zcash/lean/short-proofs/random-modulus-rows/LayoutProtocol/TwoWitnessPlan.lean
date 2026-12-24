import LayoutProtocol.ProtocolSimulator
/-! An instance of Plan with two witnesses. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
variable {F B K W L G V J I V' N N' Sy Bx E : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype Sy] [Fintype Bx] [Fintype E] {s dd dl μ k₀ t' : ℕ}

lemma layout_top (e : Basis E F B) (σ : F[X]) (h1 : σ.Monic) (h2 : σ.natDegree = μ)
    (hμ : 1 ≤ μ) : ∃ y : Layout F B (E × Fin μ) μ k₀, y.σ = σ ∧ (∀ j : E × Fin μ, j.2 + 1 = μ → (y.β j).natDegree = 0) ∧
      ∀ f : B[X], f = ∑ j : E × Fin μ, C (e j.1) * X ^ (j.2 : ℕ) * y.lift (y.cmp f j) := by
  have : Module.Finite F B := Module.Finite.of_finite
  have sm : (σ.map (algebraMap F B)).Monic := h1.map _
  have sd : (σ.map (algebraMap F B)).natDegree = μ := by rw [natDegree_map, h2]
  obtain ⟨rd, r1, r2⟩ := rd_exists (Algebra.trace F B) sm (by omega)
  rw [sd] at r2
  set s := σ.map (algebraMap F B) with hs
  let β : E × Fin μ → B[X] := fun j => C (e.traceDual j.1) * (s /ₘ X ^ (j.2 + 1 : ℕ))
  have low : ∀ j (f : B[X]), f.degree < μ → rd (β j * f) = C (e.repr (f.coeff j.2) j.1) := fun j f hf => by
    rw [horner sm sd r1 r2 j.2.2 _ hf]
    congr 1
    conv_lhs => rw [← e.sum_repr (f.coeff j.2), mul_sum, map_sum]
    simp only [mul_smul_comm, map_smul, Basis.trace_traceDual_mul, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, if_true]
  have st : ∀ j f, rd (β j * f) = X * rd (β j * (f /ₘ s)) + rd (β j * (f %ₘ s)) := fun j f => by
    rw [← r1, ← map_add]
    congr 1
    linear_combination (-β j) * modByMonic_add_div f s
  have both : ∀ (n : ℕ) (f : B[X]), f.degree < (μ * n : ℕ) → (∀ j, (rd (β j * f)).degree < n) ∧
      f = ∑ j : E × Fin μ, C (e j.1) * X ^ (j.2 : ℕ) * aeval s (rd (β j * f)) := by
    intro n
    induction n with
    | zero =>
      intro f hf
      obtain rfl : f = 0 := by simpa using (deg_lt_iff _ _).1 hf
      simp
    | succ n ih =>
      intro f hf
      obtain ⟨a, b⟩ := step_down sm sd hf
      obtain ⟨i1, i2⟩ := ih _ a
      refine ⟨fun j => ?_, ?_⟩
      · rw [st, low j _ b]
        exact deg_add_lt (deg_mul_lt natDegree_X_le (i1 j) le_rfl) ((deg_lt_iff _ _).2 (.inr (by simp)))
      · have hn : (f %ₘ s).natDegree < μ := by
          rcases (deg_lt_iff _ _).1 b with h | h
          exacts [by rw [h]; simp; omega, h]
        have e3 : f %ₘ s = ∑ j : E × Fin μ, C (e j.1) * X ^ (j.2 : ℕ) * aeval s (rd (β j * (f %ₘ s))) := by
          simp only [fun j => low j _ b, aeval_C]
          rw [Fintype.sum_prod_type_right]
          conv_lhs => rw [(f %ₘ s).as_sum_range_C_mul_X_pow' hn, ← Fin.sum_univ_eq_sum_range
            (fun i => C ((f %ₘ s).coeff i) * X ^ i)]
          refine sum_congr rfl fun p _ => ?_
          conv_lhs => rw [← e.sum_repr ((f %ₘ s).coeff p), map_sum, sum_mul]
          refine sum_congr rfl fun u _ => ?_
          rw [Algebra.smul_def, C_mul, Polynomial.algebraMap_apply]; ring
        simp only [fun j => st j f, map_add, map_mul, aeval_X, mul_add, sum_add_distrib, mul_left_comm _ s,
          ← mul_sum, ← i2, ← e3]
        rw [add_comm, modByMonic_add_div]
  refine ⟨⟨σ, h1, h2, rd, r1, β, fun j => (deg_lt_iff _ _).2 (.inr ((natDegree_C_mul_le _ _).trans_lt ?_)),
    fun j f n hf => (both n f hf).1 j, modByMonicHom (X ^ k₀), fun g => ?_, fun g hg => ?_⟩, rfl,
    fun j hj => Nat.le_zero.1 ((natDegree_C_mul_le _ _).trans (by
      rw [natDegree_divByMonic _ (monic_X_pow _), sd, natDegree_X_pow]; omega)), fun f => ?_⟩
  · rw [natDegree_divByMonic _ (monic_X_pow _), sd, natDegree_X_pow]; omega
  · rw [← degree_X_pow (R := F)]; exact degree_modByMonic_lt _ (monic_X_pow _)
  · exact (modByMonic_eq_self_iff (monic_X_pow _)).2 (by rwa [degree_X_pow])
  · simp only [lift_eq]
    exact (both (f.natDegree + 1) f ((deg_lt_iff _ _).2 (.inr (by nlinarith)))).2

/-- For σ = X^(2^j) in characteristic 2 all points have distinct images. -/
theorem points_exist [CharP B 2] (j : ℕ) : Function.Injective fun z : B => aeval z (X ^ 2 ^ j : F[X]) := by
  intro u v h
  exact (iterateFrobenius B 2 j).injective (by simpa [iterateFrobenius_def] using h)

theorem plan_exists (e : Basis E F B) (κ : Basis L B K) (ζ : Basis Bx F K) (σ : F[X]) (h1 : σ.Monic)
    (h2 : σ.natDegree = μ) (hμ : 2 ≤ μ) (hk : t' + 2 ≤ k₀) (h6 : 6 ≤ k₀) (hK : 3 ≤ Fintype.card K) (hd : 1 ≤ dd)
    (hl : 1 ≤ dl) : ∃ (G : Type) (_ : Fintype G) (x : First B K (Option G × L) L G G s dd)
      (y : Layout F B (E × Fin μ) μ k₀) (a : Arith K (Option G × L) (E × Fin μ) Unit Unit (Fin 2) Unit Unit Bx dl)
      (P : Plan x y a E t') (n : Inner F K (Option G × L) (E × Fin μ) Unit Unit dl),
      y.σ = σ ∧ x.κ = κ ∧ (∀ i, x.num i = i) ∧ a.Gives n ∧ (∀ i, #(n.D i) = 3) ∧ (∃ w, ¬ n.Wit w) ∧
      ∃ f f', P.Holds n f ∧ P.Holds n f' ∧
        ∃ p ∈ a.cells, a.ent 0 (a.cellRow (y.pp f) p) ≠ a.ent 0 (a.cellRow (y.pp f') p) := by
  obtain ⟨y, y1, y2, y3⟩ := layout_top (k₀ := k₀) e σ h1 h2 (by omega)
  obtain ⟨u₀⟩ := e.index_nonempty
  obtain ⟨l₀⟩ := κ.index_nonempty
  obtain ⟨b₀⟩ := ζ.index_nonempty
  obtain ⟨D, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset K)) hK
  obtain ⟨ν, hν, z, hz, hn⟩ := one_lt_card.1 (by omega : 1 < #D)
  let j₁ : E × Fin μ := (u₀, ⟨μ - 1, by omega⟩)
  have bd : ∀ j : E × Fin μ, (C (e j.1) * X ^ (j.2 : ℕ) : B[X]).degree < μ := fun j =>
    nat_lt ((natDegree_C_mul_X_pow_le _ _).trans_lt j.2.2)
  have dual : ∀ j j' : E × Fin μ, y.cmp (C (e j.1) * X ^ (j.2 : ℕ)) j' = if j = j' then 1 else 0 := fun j j' => by
    choose c hc using fun j' => (⟨_, eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1
      (y.cmp_deg j' _ 1 (by simpa only [mul_one] using bd j)))⟩ : ∃ c, y.cmp (C (e j.1) * X ^ (j.2 : ℕ)) j' = C c)
    have := congrArg (fun f => e.repr (coeff f j'.2) j'.1) (y3 (C (e j.1) * X ^ (j.2 : ℕ)))
    simp only [hc, lift_eq, aeval_C, Polynomial.algebraMap_apply, finsetSum_coeff, coeff_mul_C, coeff_C_mul,
      coeff_X_pow, Fintype.sum_prod_type, Fin.val_inj, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, if_true] at this
    simp only [mul_comm (e _) (algebraMap F B _), ← Algebra.smul_def, Basis.repr_sum_self] at this
    rw [hc, ← this]
    by_cases a : j'.2 = j.2 <;> by_cases b : j.1 = j'.1 <;> simp [a, b, Prod.ext_iff, eq_comm (a := j.2)]
  let G := Option (Option (Option (Fin 3 × Fin 5)) × Bx)
  let x : First B K (Option G × L) L G G s dd := ⟨Function.Embedding.refl _, κ, fun a => Finsupp.single a 1,
    ⟨Finsupp.single_left_injective one_ne_zero, by simp, fun a => by rwa [Finsupp.sum_single_index rfl]⟩,
    fun j => X ^ (j : ℕ), fun j => degree_X_pow _⟩
  let a : Arith K (Option G × L) (E × Fin μ) Unit Unit (Fin 2) Unit Unit Bx dl :=
    { D := fun _ => D, three := fun _ => hD.ge, ν := ν, hν := hν, o := fun _ => ν, ho := fun _ => hν
      cell := fun p => if p = (z, z, z) then some ((some none, l₀), j₁) else none, ζ := ζ
      wN := fun b => ((some (some (none, b)), l₀), j₁), wQ0 := fun b => ((some (some (some none, b)), l₀), j₁)
      wQ := fun i e b => ((some (some (some (some (i, e)), b)), l₀), j₁)
      ent := fun n => lcoeff K (t' + n), ent0 := fun i d => lcoeff K (2 * i + d)
      S := fun _ => MvPolynomial.X (.inl 0) * MvPolynomial.X (.inl 1)
      S_deg := fun _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp), c := 0
      Γ := fun _ _ _ => 1, y := fun _ => 0, lam := fun _ => Finsupp.single () 1
      monos := ⟨fun _ _ _ => rfl, fun _ => by simp, fun _ => by simpa using hl⟩ }
  have sl : ∀ q, a.slot q = ((some (some q), l₀), j₁) := by rintro ⟨_ | _ | q, b⟩ <;> rfl
  have hc : (z, z, z) ∈ a.cells := by simp [a, Arith.cells, hz, hn.symm]
  have lhs : ∀ w : Option G × L → E × Fin μ → F[X], a.lhs () w = algebraMap F K ((w (some none, l₀) j₁).coeff t') *
      algebraMap F K ((w (some none, l₀) j₁).coeff (t' + 1)) := fun w => by
    rw [Arith.lhs, sum_eq_single (z, z, z) (fun p _ h => by simp [a, Arith.sym, Arith.cellRow, h])
      fun h => absurd hc h]
    simp [a, Arith.sym, Arith.cellRow, Arith.row]
  let kind : Option G × L → Kind := fun i => i.1.elim .mask fun g => g.elim .cell fun q =>
    if q = (none, b₀) ∧ i.2 = l₀ then .prime else .wide
  let P : Plan x y a E t' :=
    { e := e, b := fun j => C (e j.1) * X ^ (j.2 : ℕ), b_deg := bd, dual := fun j j' => by convert dual j j'
      ph0 := fun u => (u, ⟨0, by omega⟩), b_ph0 := fun u => by simp, ζ := ζ, hζ := rfl, b₀ := b₀, kind := kind
      mask := by
        rintro ⟨_ | _ | q, l⟩
        · simp [kind, x]
        · simp [kind, x]
        · simp only [kind, Option.elim]; split_ifs <;> simp [x]
      masks := fun l => ⟨_, rfl⟩
      prime := by
        rintro ⟨_ | _ | q, l⟩
        · simp [kind, a]
        · simp [kind, a]
        · simp only [kind, Option.elim]
          split_ifs with h
          · simp [a, h.1, h.2]
          · refine ⟨fun h => by simp at h, fun e => absurd ?_ h⟩
            simpa [a, G] using e
      top := y2 j₁ (by simp [j₁]; omega)
      cells := fun p q h => by
        simp only [a] at h
        split_ifs at h
        obtain rfl := Option.some.inj h
        rfl
      own := fun q q' h => by simpa [sl, G] using h
      wide := fun q h => by simp [sl, kind, h]
      phase := fun q u h => by
        rw [sl] at h
        have := congrArg (fun j : E × Fin μ => (j.2 : ℕ)) h
        simp only [j₁] at this; omega
      ht := by omega
      noH := fun n v h => coeff_eq_zero_of_degree_lt (deg_lt_mono h (Nat.le_add_right _ _))
      bs := fun i d => X ^ (2 * i + d)
      bs_deg := fun i d h => nat_lt (by
        have : d < #D - 1 := h
        rw [natDegree_X_pow]; omega)
      bs_dual := fun i d h i' d' h' => by
        have : d < #D - 1 := h
        have : d' < #D - 1 := h'
        simp only [a, lcoeff_apply, Polynomial.map_pow, map_X, coeff_X_pow, Fin.ext_iff]
        exact if_congr (by omega) rfl rfl }
  obtain ⟨n, g, -⟩ := arith_inner (F := F) a
  let f' : Option G × L → B[X] := Pi.single (some none, l₀) (y.lift (X ^ t') * P.b j₁)
  have d' : ∀ i, (f' i).degree < (μ * k₀ : ℕ) := fun i => by
    by_cases h : i = (some none, l₀)
    · rw [h, show f' _ = _ from Pi.single_eq_same _ _]
      exact deg_mul_lt (lift_deg y _).le (bd j₁) (by rw [natDegree_X_pow]; nlinarith)
    · rw [show f' i = 0 from Pi.single_eq_of_ne h _]; exact (deg_lt_iff _ _).2 (.inl rfl)
  have c' : y.pp f' (some none, l₀) j₁ = X ^ t' := by
    rw [pp_eq y d']
    simp only [f', Pi.single_eq_same, cmp_lift, P.dual, if_true, mul_one]
  have c0 : y.pp (0 : Option G × L → B[X]) (some none, l₀) j₁ = 0 := by simp [Layout.pp, cmp_zero]
  refine ⟨G, inferInstance, x, y, a, P, n, y1, rfl, fun _ => rfl, g, fun i => by rw [g.D]; exact hD,
    ⟨fun _ _ => X ^ t' + X ^ (t' + 1), fun h => ?_⟩, 0, f',
    ⟨fun _ => (deg_lt_iff _ _).2 (.inl rfl), fun _ _ => rfl, fun _ => ?_⟩,
    ⟨d', fun i h => Pi.single_eq_of_ne (fun e => h (by rw [e]; rfl)) _, fun _ => ?_⟩, _, hc, ?_⟩
  · have := h ()
    rw [g.lhs, g.y, lhs] at this
    simp [a, coeff_X_pow] at this
  · rw [g.lhs, g.y, lhs, c0]; simp [a]
  · rw [g.lhs, g.y, lhs, c']; simp [a, coeff_X_pow]
  · simp [a, Arith.cellRow, Arith.row, c0, c']
end ClaimLayer.LayerProofs
