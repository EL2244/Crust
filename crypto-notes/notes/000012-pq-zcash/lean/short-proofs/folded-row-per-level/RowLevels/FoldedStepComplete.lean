import PolyMultipliers.SumcheckComposition
import PolyMultipliers.LateMultipliers
import RowLevels.FoldedStepDefinitions
/-! Completeness of stepH; the data of the next-table test exist. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStep.FoldedRowProofs
open PolyMultLevels
variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd]
  [Module F Rd] {ν μ : ℕ} {Dom : Finset B} {σ : Split B B (Fin ν → Bool) μ} (θ : Basis (Fin 3) B F)
  (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X]) (V : Dom → F) {p : (Fin ν → Bool) → Rd} {o : End F Rd ν} {n t N As : ℕ}
  {Rn : Type} [AddCommGroup Rn] [Module F Rn]

lemma base {M : Type} [AddCommGroup M] [Module F M] (L : B[X] → M) (h1 : ∀ a b, L (a + b) = L a + L b)
    (h2 : ∀ c a, L (C c * a) = algebraMap B F c • L a) : ∃ L' : F[X] →ₗ[F] M, ∀ g, L' (g.map (algebraMap B F)) = L g := by
  refine ⟨(basisMonomials F).constr F fun n => L (X ^ n), fun g => ?_⟩
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, h1]
  | monomial n a =>
    rw [map_monomial, ← mul_one (algebraMap B F a), ← smul_eq_mul, ← smul_monomial, map_smul,
      ← C_mul_X_pow_eq_monomial (a := a), h2]
    exact congrArg _ ((basisMonomials F).constr_basis F _ n)

theorem next_exists (hζ : IsGenerator B o.ζ) (cell : (Fin n → Bool) → B[X] →ₗ[B] B[X]) (val : Dual F F[X])
    (v : F) (ra : (Fin n → Bool) → Dual F Rn) (rp : (Fin n → Bool) → Rn)
    (ride : ∑ b, ra b (rp b) = o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u)) :
    ∃ x : Next σ p Rn o n, (∀ b g, x.cell b g = cell b g) ∧ x.val = val ∧ x.v = v ∧ x.ra = ra ∧ x.rp = rp := by
  have : Module.Finite B F := Module.Finite.of_finite
  have r := realises_product σ hζ (fun _ : Unit => 0) (eqw o.out.1)
  obtain ⟨Φ, hΦ⟩ := base (F := F) (fun g => ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp g u)) r.add fun c a => by simpa using r.semi (C c) a
  choose cF hc using fun b => base (F := F) (fun g => (cell b g).map (algebraMap B F)) (by simp) fun c a => by
    rw [← smul_eq_C_mul, map_smul, Polynomial.map_smul]
  exact ⟨⟨fun b => cell b, cF, hc, Φ, hΦ, val, v, ra, rp, ride⟩, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

lemma cube_end {M : Type} [AddCommGroup M] [Module F M] : ∀ (n : ℕ) (w : (Fin n → Bool) → Dual F M) (v : F),
    (cubeRounds n w v).All fun e => e.2.1 = ∑ b, eqw e.1 b • w b
  | 0, w, v => by simp [cubeRounds, Proto.All, eqw, Fintype.sum_subsingleton _ ![], - univ_unique]
  | n + 1, w, v => fun q ξ => (Proto.all_bind _ _).2 ((cube_end n _ _).mono fun o ho => by
      exact ho.trans (sum_eqw_cons ξ o.1 w).symm)

lemma sum_append {A : Type} [AddCommMonoid A] {m u : ℕ} (f : (Fin (m + u) → Bool) → A) :
    ∑ b, f b = ∑ b : Fin m → Bool, ∑ d : Fin u → Bool, f (Fin.append b d) := by
  rw [← (Fin.appendEquiv m u).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_eqw : ∀ (n : ℕ) (r : Fin n → F), ∑ b, eqw r b = 1
  | 0, r => by simp [eqw]
  | n + 1, r => by
    have := sum_eqw_cons (V := F) (r 0) (Fin.tail r) fun _ => 1
    simp only [Fin.cons_self_tail, smul_eq_mul, mul_one, sub_add_cancel] at this
    rw [this, sum_eqw n]

theorem next_riders (hζ : IsGenerator B o.ζ) {m u : ℕ} {J : Type} [Fintype J]
    (cell : (Fin (m + u) → Bool) → B[X] →ₗ[B] B[X]) (val : Dual F F[X]) (v : F)
    (E : (Fin m → Bool) → J → F[X]) (c : (Fin m → Bool) → J → F) (hh : o.h = ∑ b, ∑ j, c b j • E b j) :
    ∃ x : Next σ p (Option J → F) o (m + u), (∀ b g, x.cell b g = cell b g) ∧ x.val = val ∧ x.v = v ∧
      ∀ (θ : Basis (Fin 3) B F) (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X]) {Dom : Finset B} (V : Dom → F) {t : ℕ}
        {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) (ε : ℝ≥0), (x.test θ τ Xs V pts ε).All fun e =>
        let r := fun i => e.1 (Fin.castAdd u i)
        e.2.1 (0, ∑ b, eqw e.1 b • x.rp b) =
          (∑ j, (∑ b, eqw r b * o.out.2.1 (E b j, 0)) * ∑ b, eqw r b * c b j) * ∏ i, e.1 (Fin.natAdd m i) +
          o.out.2.1 (0, ∑ u, eqw o.out.1 u • p u) * ∏ i, e.1 i := by
  let top : ∀ {k : ℕ}, (Fin k → Bool) → F := fun d => if d = fun _ => true then 1 else 0
  let a : Option J → (Fin (m + u) → Bool) → F := fun j b => j.elim (o.out.2.1 (0, ∑ u, eqw o.out.1 u • p u) * top b)
    fun j => o.out.2.1 (E (fun i => b (Fin.castAdd u i)) j, 0) * top fun i => b (Fin.natAdd m i)
  let f : Option J → (Fin (m + u) → Bool) → F := fun j b => j.elim 1 (c fun i => b (Fin.castAdd u i))
  have et : ∀ {k : ℕ} (r : Fin k → F), ∑ d, eqw r d * top d = ∏ i, r i := fun r => by simp [top, eqw]
  have ap : ∀ {a b : ℕ} (ξ : Fin (a + b) → F) (u : Fin a → Bool) (v : Fin b → Bool), eqw ξ (Fin.append u v) =
      eqw (fun i => ξ (Fin.castAdd b i)) u * eqw (fun i => ξ (Fin.natAdd a i)) v := fun ξ u v => by
    simp [eqw, Fin.prod_univ_add]
  have key : ∀ g w : Option J → F, (∑ j, g j • LinearMap.proj j : Dual F (Option J → F)) w = ∑ j, g j * w j :=
    fun g w => by simp
  obtain ⟨x, h1, h2, h3, h4, h5⟩ := next_exists (σ := σ) (p := p) (Rn := Option J → F) hζ cell val v
    (fun b => ∑ j, a j b • LinearMap.proj j) (fun b j => f j b) (by
      have e : (o.h, ∑ u, eqw o.out.1 u • p u) = (0, ∑ u, eqw o.out.1 u • p u) + ∑ b, ∑ j, c b j • (E b j, (0 : Rd)) :=
        Prod.ext (by simp [hh, Prod.fst_sum]) (by simp [Prod.snd_sum])
      rw [e, map_add]
      simp only [key]
      simp only [smul_eq_mul, Fintype.sum_option, sum_add_distrib, a, f, Option.elim, map_sum, map_smul]
      congr 1
      · simp [top]
      · rw [sum_append]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_comm]
        simp [top, mul_comm])
  refine ⟨x, h1, h2, h3, fun θ τ Xs _ V _ _ _ pts ε c' => (cube_end _ _ _).mono fun e he => ?_⟩
  have k : e.2.1 (0, ∑ b, eqw e.1 b • x.rp b) = ∑ j, (∑ b, eqw e.1 b * a j b) * ∑ b, eqw e.1 b * f j b := by
    rw [he]
    simp only [h4, h5, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coprod_apply, map_zero, zero_add,
      LinearMap.proj_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, mul_sum, sum_mul, mul_assoc]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
  have A : ∀ j, ∑ b, eqw e.1 b * a (some j) b =
      (∑ b, eqw (fun i => e.1 (Fin.castAdd u i)) b * o.out.2.1 (E b j, 0)) * ∏ i, e.1 (Fin.natAdd m i) := fun j => by
    rw [sum_append, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [← et, mul_sum]
    exact sum_congr rfl fun d _ => by simp only [a, ap, Option.elim, Fin.append_left, Fin.append_right]; ring
  have C : ∀ j, ∑ b, eqw e.1 b * f (some j) b = ∑ b, eqw (fun i => e.1 (Fin.castAdd u i)) b * c b j := fun j => by
    rw [sum_append]
    refine sum_congr rfl fun b _ => ?_
    simp only [f, ap, Option.elim, Fin.append_left]
    rw [← sum_mul, ← mul_sum, sum_eqw, mul_one]
  have A0 : ∑ b, eqw e.1 b * a none b = o.out.2.1 (0, ∑ u, eqw o.out.1 u • p u) * ∏ i, e.1 i := by
    rw [← et, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have C0 : ∑ b, eqw e.1 b * f none b = 1 := (sum_congr rfl fun _ _ => mul_one _).trans (sum_eqw _ _)
  dsimp only
  rw [k, Fintype.sum_option, A0, C0, mul_one]
  refine (add_comm _ _).trans (congrArg (· + _) (Eq.trans (sum_congr rfl fun j _ => ?_) (sum_mul _ _ _).symm))
  rw [A, C, mul_right_comm]

theorem stepFixedWord_complete (x : Next σ p Rn o n) {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) (ε : ℝ≥0)
    (T : (Fin n → Bool) → B[X]) (hv : o.Valid σ θ τ Xs V p N #Dom (∑ b, x.cell b (T b)))
    (h1 : x.val ((∑ b, x.cell b (T b)).map (algebraMap B F)) = x.v) :
    (x.test θ τ Xs V pts ε).Complete fun e =>
      e.2.1 (∑ b, eqw e.1 b • (T b).map (algebraMap B F), ∑ b, eqw e.1 b • x.rp b) = e.2.2 := by
  intro c
  obtain ⟨⟨-, a2, a3⟩, a4, a5⟩ := hv
  have a6 := fun y => (mem_filter.1 ((eq_univ_of_card _ (le_antisymm (card_le_univ _)
    ((Fintype.card_coe _).trans_le a3))).ge (mem_univ y))).2
  dsimp only
  convert cube_complete (F := F) (V := F[X] × Rn) n _ (fun b => ((T b).map (algebraMap B F), x.rp b)) using 4
  · exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  · simp only [LinearMap.coprod_apply, LinearMap.comp_apply, x.cell_map, sum_add_distrib, ← map_sum,
      ← Polynomial.map_sum, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, x.ride]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, leval_apply,
      eval_map_algebraMap, x.Φ_map, aeval_algebraMap_apply_eq_algebraMap_eval, a2, a4, a5, h1, ← a6]
    simp only [ev, Algebra.algebraMap_self, RingHom.id_apply]
    ring

theorem folded_step_complete {H : ℕ} {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    (hX : ∀ l, (Xs l).degree = (l : ℕ)) (hN : μ * H + 3 * μ + 3 ≤ N) (ω : (Fin ν → Bool) → Dual F (F[X] × Rd))
    (f : Table B (Fin 3 × (Fin ν → Bool)) H) (ε₁ ε₂ : ℝ≥0) :
    (stepH H Z ω (∑ u, ω u (PolyMultLevels.fold θ fun a => (f (a, u) : B[X]), p u)) ε₁ ε₂).Complete fun o =>
      ∃ G, o.Valid σ θ τ Xs (fun x : Dom => ev (σ.word θ f) x) p N #Dom G := by
  have : Module.Finite B F := Module.Finite.of_finite
  have hc : finrank B F = 3 := by rw [finrank_eq_card_basis θ, Fintype.card_fin]
  have hf : ∀ j, (f j : B[X]).degree < H := fun j => mem_degreeLT.1 (f j).2
  refine fun χ => ⟨fun a j => aeval (χ j).1 (σ.asm fun u => f (a, u)), (Proto.complete_bind _ _).2
    ((cube_complete ν ω _).mono fun o ho => ⟨⟨_, mem_degreeLT.2 (fold_deg (fun j => θ j.1 * eqw o.1 j.2) hf)⟩,
      fun a => ⟨∑ i, psi σ θ τ Xs a.1 a.2 i * σ.asm fun u => f (i, u), ?_⟩⟩)⟩
  have r0 := realises_product σ (hZ _ a.1.2) θ (eqw o.1)
  have r := Realises.late (σ := σ) (t := 3) (z := fun i => ∑ l, C (τ (a.2 l * θ i)) * Xs l)
    { r0 with deg := fun i => (r0.deg i).trans (by rw [hc]; omega) } (y := fun j => θ j.1 * eqw o.1 j.2)
    (Φ := fun g => ∑ u, eqw o.1 u * aeval a.1.1 (σ.cmp g u)) fun i =>
      natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_le _ _).trans (by
        rw [natDegree_eq_of_degree_eq_some (hX l)]; omega)
  refine ⟨⟨deg_sum_lt _ fun i _ => deg_mul_lt (r.deg i) (σ.asm_deg fun u => hf _) (by rw [hc]; omega),
    fun j => by simp, ?_⟩, r.apply_asm fun j => f j, Eq.trans (congrArg _ (Prod.ext ?_ ?_)) ho⟩
  · rw [passing, filter_true_of_mem, card_univ, Fintype.card_coe]
    intro x _
    simp only [ev_sum, ev_mul, Split.word, ev_C, ev_map, mul_comm (θ _), ← Algebra.smul_def, θ.repr_sum_self]
  · simp only [Prod.fst_sum, Prod.smul_fst, PolyMultLevels.fold, Fintype.sum_prod_type_right, C_mul', smul_sum, smul_smul,
      mul_comm]
  · simp only [Prod.snd_sum, Prod.smul_snd]
end FoldedRowStep.FoldedRowProofs
