import LinearClosure
/-! The hypotheses of folds_small_shape and folds_large_shape hold together for a relation with one witness,
and the level is complete. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace ShortAgreementSets.Instance
variable {K F Pos : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K] [Fintype K]
  [Fintype F] [CharP F 2] [Fintype Pos] {Dom : Finset K}

/-- a fixed nonzero combination of the weights stays nonzero, at 1/|F| a round -/
lemma stay {O R : Type} [Fintype R] {n : ℕ} {y : O → R → F} {c : R → F} {b : R → Fin n → Bool}
    {k : (Fin n → Unit × F) → O} (h : ∀ t i, y (k t) i = c i * eq2 t (b i)) {l : R → F}
    (hl : ∑ i, l i • (MvPolynomial.C (c i) * eqP F (b i)) ≠ 0) :
    (rounds (0 + (1 : ℕ) / Fintype.card F) n k).RBR fun o => ∑ i, l i * y o i ≠ 0 :=
  (Folds.inv (good := fun _ => True) (fun n v => ∀ l' ∈ ({l} : Finset (R → F)), ∑ i, l' i • v i ≠ 0)
    (fun n v δ hδ hi => by simpa using keep _ hδ hi) (folds_rounds 0 1 n y c b k h)
    (Proto.rbr_of_forall (fun _ => trivial) _) (by simpa using hl)).mono fun o ho e => ho.2 l (by simp) (by
      simp only [MvPolynomial.smul_eq_C_mul, ← map_mul, ← map_sum, e, map_zero])

variable (Λ : Level K F Pos Dom) {n₁ : ℕ} (e : Fin Λ.w × Unit ≃ (Fin n₁ → Bool) × Fin 3)
  (v : Basis (Fin 3) K F)

/-- The statement is an array f₀, its only witness is f₀, and h must be the fold of f₀. -/
noncomputable def err (f₀ : Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H)
    (o : (Unit × (Fin n₁ → Unit × F)) × (Fin Λ.l → Unit × F)) (h : F[X]) : F :=
  if h = fold (claim Λ e v (fun _ _ => 0) o).weight (fun j => (f₀ j : K[X])) then 0 else 1

/-- hc holds with 1/|F| in each fold. -/
theorem hc (f₀ : Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H) :
    (Λ.inClear (.done f₀) (fun _ => pi0 Λ Unit n₁ (.done ()) (0 + (1 : ℕ) / Fintype.card F)
      (0 + (1 : ℕ) / Fintype.card F)) (fun a => claim Λ e v (err Λ e v a)) fun _ => some).Knowledge
      fun a w => w = a := by
  intro f
  refine (Proto.rbr_bind _ _).2 ?_
  by_cases hf : f = f₀
  · exact Proto.rbr_of_forall (fun _ _ => ⟨f, rfl, hf⟩) _
  obtain ⟨⟨i₀, u₀⟩, hj⟩ := Function.ne_iff.1 hf
  obtain ⟨m, hm⟩ : ∃ m, ((f (i₀, u₀) : K[X]) - f₀ (i₀, u₀)).coeff m ≠ 0 := not_forall.1 fun h =>
    hj (Subtype.ext (sub_eq_zero.1 (Polynomial.ext h)))
  let d : Fin Λ.w → (Fin Λ.l → Bool) → K := fun i u => ((f (i, u) : K[X]) - f₀ (i, u)).coeff m
  refine rbr_seq.2 ((stay (y := fun (o : Unit × (Fin n₁ → Unit × F)) (i : Fin Λ.w × Unit) =>
      v (e i).2 * eq2 o.2 (e i).1) (c := fun i => v (e i).2) (b := fun i => (e i).1)
      (k := fun t => ((), t)) (fun _ _ => rfl) (l := fun i => algebraMap K F (d i.1 u₀)) fun h => hm ?_).mono
    fun o ho => (stay (y := eq2) (c := 1) (b := fun u => u) (k := id) (by simp)
      (l := fun u => ∑ i : Fin Λ.w × Unit, algebraMap K F (d i.1 u) * (v (e i).2 * eq2 o.2 (e i).1))
      fun h => ho ?_).mono fun o' ho' hacc => (ho' ?_).elim)
  · refine Fintype.linearIndependent_iff.1 ((eqP_indep v.linearIndependent).comp e e.injective)
      (fun i => d i.1 u₀) ?_ (i₀, ())
    simpa only [algebraMap_smul, Function.comp] using h
  · refine Fintype.linearIndependent_iff.1 (eqP_indep' (F := F)) (fun u => ∑ i : Fin Λ.w × Unit,
      algebraMap K F (d i.1 u) * (v (e i).2 * eq2 o.2 (e i).1)) ?_ u₀
    simpa only [Pi.one_apply, map_one, one_mul] using h
  · have h1 : fold (claim Λ e v (fun _ _ => 0) (o, o')).weight (fun j => (f j : K[X])) =
        fold (claim Λ e v (fun _ _ => 0) (o, o')).weight (fun j => (f₀ j : K[X])) := by
      by_contra hn
      exact one_ne_zero ((if_neg hn).symm.trans hacc)
    have h2 := sub_eq_zero.2 (congrArg (coeff · m) h1)
    simp only [fold_coeff, ← sum_sub_distrib, ← mul_sub, ← map_sub, ← coeff_sub, Fintype.sum_prod_type,
      Claim.weight, claim] at h2
    rw [← h2, sum_comm]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, sum_mul, d, eq2]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).trans (mul_comm _ _)

/-- Completeness of the whole scheme, when no column challenge equals 1. -/
theorem level_complete (h3 : finrank K F = 3) {St O Wit : Type} {past : Proto St} {π : St → Proto O}
    {cl : St → O → Claim F Λ.w Λ.l} (hθ : ∀ a o j, (cl a o).θ j ≠ 1) {ext : St → _ → Option Wit}
    {Off : Set (Dom → K)} (h0 : 0 ∈ Off) {ε₁ εζ εq : ℝ≥0} {later : St → Λ.View O → Proto Prop}
    (hp : past.Complete fun a => ∃ f : Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H, (π a).Complete fun o =>
      (cl a o).err (fold (cl a o).weight fun j => (f j : K[X])) = 0)
    (hl : ∀ a p, p.Short → p.merged (cl a p.o) → (later a p).Complete id) (A pr As) :
    (concreteLevel' Λ past π cl ext Off ε₁ εζ εq later A pr As).Complete (·.accept) :=
  (Proto.complete_bind _ _).2 (hp.mono fun a ⟨f, hf⟩ => (Proto.complete_bind _ _).2
    ((Λ.complete h3 h0 ε₁ εζ εq f hf).mono fun p h => (Proto.complete_bind _ _).2
      ((hl a p h.1 (h.2 (hθ a _)).2).mono fun _ b => ⟨(h.2 (hθ a _)).1, b⟩)))

abbrev K0 : Type := GaloisField 2 64
abbrev F0 : Type := FiniteField.Extension K0 2 3

/-- A closed instance of folds_small_shape: the level proves that its table holds the array f₀, and the
verifier checks the merged equation itself. -/
theorem witness_small : ∃ (_ : Fintype K0) (_ : Fintype F0) (_ : CharP F0 2) (Dom : Finset K0)
    (Λ : Level K0 F0 (Fin 38 × Bool × Fin 64) Dom) (e : Fin Λ.w × Unit ≃ (Fin 3 → Bool) × Fin 3)
    (v : Basis (Fin 3) K0 F0), #Dom = 34816 ∧ (∀ q, #(Λ.str q) = 2048) ∧
    (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 24, 3, 25, 37, 17) ∧ ∀ f₀ A pr,
    (concreteLevel' Λ (.done f₀) (fun _ => pi0 Λ Unit 3 (.done ())
      (0 + (1 : ℕ) / Fintype.card F0 + (325 : ℕ) / Fintype.card F0)
      (0 + (1 : ℕ) / Fintype.card F0 + (2 ^ 52 : ℕ) / Fintype.card F0))
      (fun a => claim Λ e v (err Λ e v a)) (fun _ => some) Set.univ (1 / 2 ^ 137) (1 / 2 ^ 148) (1 / 2 ^ 118)
      (fun a p => .done (p.merged (claim Λ e v (err Λ e v a) p.o))) A pr 326).Knowledge fun a w => w = a := by
  have fK : Fintype K0 := Fintype.ofFinite _
  have fF : Fintype F0 := Fintype.ofFinite _
  have cF : CharP F0 2 := charP_of_injective_algebraMap (algebraMap K0 F0).injective 2
  have hK : Fintype.card K0 = 2 ^ 64 := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 64 (by norm_num)
  have h3 : finrank K0 F0 = 3 := FiniteField.finrank_extension _ _ _
  obtain ⟨Dom, Λ, h, hn, hm⟩ := Level.exists (F := F0) hK h3 24 3 25 37 17 2048 (by norm_num)
  have h' := h
  simp only [Prod.mk.injEq] at h'
  let e : Fin Λ.w × Unit ≃ (Fin 3 → Bool) × Fin 3 := Fintype.equivOfCardEq (by simp [h'])
  let v := Module.finBasisOfFinrankEq K0 F0 h3
  exact ⟨fK, fF, cF, Dom, Λ, e, v, hn, hm, h, fun f₀ A pr =>
    folds_small_shape Λ e v (hc Λ e v f₀)
      (later := fun a p => .done (p.merged (claim Λ e v (err Λ e v a) p.o))) (fun _ _ _ h => h) Set.univ A pr hK hn hm h⟩
#print axioms level_complete
#print axioms hc
#print axioms witness_small
end ShortAgreementSets.Instance
