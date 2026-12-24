import PairwiseLevelRanks
import Support.GoodSetReduction

/-! Kernels as modules, and the spaces cut from one vector. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false)
variable {F ι R : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  {x : ι → F} {κ : ℕ} {S T E : Finset ι} {v : ι → R → F}

noncomputable def pgL (x : ι → F) (v : ι → R → F) (S : Finset ι) : (ι → F) →ₗ[F] PG F R :=
  (P x S).prod (LinearMap.pi fun i => P x S ∘ₗ LinearMap.mulRight F fun s => v s i)
lemma pg_sub (h : S ⊆ E) {l : ι → F} (hl : l ∈ dual x κ S) : pg x v E l = Z x (E \ S) • pg x v S l :=
  Prod.ext (P_sub h hl.1) (funext fun i => P_sub h (l := fun s => l s * v s i) fun u hu => by
    rw [hl.1 u hu, zero_mul])
lemma pg_Vs {m} (hc : S.card = κ + m) {l} (a : l ∈ dual x κ S) : pg x v S l ∈ Vs x v κ S m :=
  ⟨fun n hn => P_coeff a (by omega), fun i n hn => P_coeff (κ := 0)
    (l := fun s => l s * v s i) ⟨fun s hs => by simp [a.1 s hs], by simp⟩ (by omega),
    fun s hs => mem_Ag.1 (pg_Ag l hs)⟩
lemma pg_onto (hS : Tr x S) {m} (hc : S.card = κ + m) :
    m ≤ finrank F (Vs x v κ S m) ∧ ∀ a ∈ Vs x v κ S m, ∃ l ∈ dual x κ S, pg x v S l = a := by
  obtain ⟨_, t⟩ := Vs_top (v := v) hS hc.ge
  have r := rank_null (pgL x v S) (dual x κ S)
  rw [show dual x κ S ⊓ LinearMap.ker (pgL x v S) = ⊥ from eq_bot_iff.2 fun l h => funext fun s => by
    have h0 : P x S l = 0 := congrArg Prod.fst h.2
    by_cases hs : s ∈ S
    · have := P_eval (x := x) hs l
      rw [h0, eval_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (Z_ne hS hs)
    · exact h.1.1 s hs, finrank_bot] at r
  have g := dual_ge (x := x) hc
  have le : (dual x κ S).map (pgL x v S) ≤ Vs x v κ S m := by rintro _ ⟨l, a, rfl⟩; exact pg_Vs hc a
  have := Submodule.finrank_mono le
  exact ⟨by omega, fun a h => (Submodule.eq_of_le_of_finrank_le le (by omega)).ge h⟩

lemma cut_few {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] (D : Finset ι → Submodule F V)
    (h1 : ∀ s U, D (insert s U) ≤ D U) (h2 : ∀ U, (∀ s ∈ T, D U ≤ D (insert s U)) → D U ≤ D T) :
    ∀ k, finrank F (D T) + k ≤ finrank F V → ∃ U ⊆ T, U.card ≤ k ∧ finrank F (D U) + k ≤ finrank F V
  | 0, _ => ⟨∅, empty_subset _, le_rfl, Submodule.finrank_le _⟩
  | k + 1, h => by
    obtain ⟨U, a, b, c⟩ := cut_few D h1 h2 k (by omega)
    by_cases e : ∀ s ∈ T, D U ≤ D (insert s U)
    · have := Submodule.finrank_mono (h2 U e)
      exact ⟨U, a, by omega, by omega⟩
    push Not at e
    obtain ⟨s, s1, s2⟩ := e
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (h1 s U) s2)
    have := card_insert_le s U
    exact ⟨_, insert_subset s1 a, by omega, by omega⟩

variable {A M G : Type} [CommRing A] [Algebra F A] [AddCommGroup M] [Module F M] [AddCommGroup G] [Module F G]
/-- γ kills no nonzero Θ-stable subspace of A -/
def Cl (Θ : A) (γ : A × M →ₗ[F] G) : Prop :=
  ∀ Y : Submodule F A, (∀ a ∈ Y, Θ * a ∈ Y) → (∀ a ∈ Y, γ (a, 0) = 0) → Y = ⊥
lemma Dl_smul (Θ : A) (Φ : R → A) (Y : A) (f : F[X]) (a : PG F R) : Dl Θ Φ Y (f • a) = aeval Θ f * Dl Θ Φ Y a := by
  simp [Dl, mul_sub, mul_sum, mul_left_comm]
noncomputable def DlL (Θ : A) (Φ : R → A) (Y : A) : PG F R →ₗ[F] A where
  toFun := Dl Θ Φ Y
  map_add' b c := by simp [Dl, mul_add, sum_add_distrib]; ring
  map_smul' c b := by simp [Dl, smul_sub, smul_sum]
/-- the pairs whose defect at the sample is zero -/
noncomputable def KD0 (F : Type) [Field F] [Fintype F] [Algebra F A] (Θ : A) (Φ : R → A) (Y : A) :
    Submodule F[X] (PG F R) where
  carrier := {a | Dl Θ Φ Y a = 0}
  zero_mem' := (DlL Θ Φ Y).map_zero
  add_mem' := fun {a b} ha hb => ((DlL Θ Φ Y).map_add a b).trans (by
    show Dl Θ Φ Y a + Dl Θ Φ Y b = 0
    rw [ha, hb, add_zero])
  smul_mem' := fun c a ha => (Dl_smul _ _ _ c a).trans (by rw [ha, mul_zero])

noncomputable def cm (g : A →ₗ[F] F) (f : A[X]) : F[X] := f.sum fun n a => monomial n (g a)
lemma cm_coeff (g : A →ₗ[F] F) (f : A[X]) (n) : (cm g f).coeff n = g (f.coeff n) := by
  simp only [cm, Polynomial.sum, finsetSum_coeff, coeff_monomial, sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]
lemma cm_mul (g : A →ₗ[F] F) (c : F[X]) (f : A[X]) : cm g (c.map (algebraMap F A) * f) = c * cm g f := by
  ext n; simp [cm_coeff, coeff_mul, ← Algebra.smul_def]
lemma cm_eval (g : A →ₗ[F] F) (f : A[X]) (a : F) : (cm g f).eval a = g (f.eval (algebraMap F A a)) := by
  rw [cm, Polynomial.sum, eval_finsetSum, eval_eq_sum, Polynomial.sum, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [eval_monomial, ← map_pow, mul_comm (f.coeff n), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
noncomputable def Np (Φ : R → A) (Y : A) (a : PG F R) : A[X] :=
  ∑ i, C (Φ i) * (a.2 i).map (algebraMap F A) - C Y * a.1.map (algebraMap F A)
lemma Np_smul (Φ : R → A) (Y : A) (f : F[X]) (a : PG F R) : Np Φ Y (f • a) = f.map (algebraMap F A) * Np Φ Y a := by
  simp [Np, mul_sub, mul_sum, mul_left_comm]
lemma Np_div {Θ : A} {Φ : R → A} {Y : A} {a : PG F R} (h : a ∈ KD0 F Θ Φ Y) :
    (X - C Θ) * (Np Φ Y a /ₘ (X - C Θ)) = Np Φ Y a :=
  mul_divByMonic_eq_iff_isRoot.2 (by
    have : Dl Θ Φ Y a = 0 := h
    simpa [Np, IsRoot, eval_finsetSum, eval_map_algebraMap, Dl] using this)

variable (x κ) in
/-- functionals g with g(G0) = z p0, deg z < κ, z = g(W) on U -/
noncomputable def DU (W : ι → A × M) (G0 : A[X]) (p0 : F[X]) (U : Finset ι) : Submodule F (Dual F (A × M)) where
  carrier := {g | ∃ z ∈ degreeLT F κ, cm (g ∘ₗ LinearMap.inl F A M) G0 = z * p0 ∧ ∀ s ∈ U, z.eval (x s) = g (W s)}
  zero_mem' := ⟨0, zero_mem _, by ext n; simp [cm_coeff], by simp⟩
  add_mem' := fun ⟨z, a, b, c⟩ ⟨z', a', b', c'⟩ => ⟨z + z', add_mem a a', by
    rw [add_mul, ← b, ← b']; ext n; simp [cm_coeff], fun s h => by simp [c s h, c' s h]⟩
  smul_mem' := fun t _ ⟨z, a, b, c⟩ => ⟨t • z, Submodule.smul_mem _ _ a, by
    rw [smul_mul_assoc, ← b]; ext n; simp [cm_coeff], fun s h => by simp [c s h]⟩

variable {W0 : ι → A} {Θ Y : A} {Φ : R → A}
  (hWm : ∀ s, W0 s * (algebraMap F A (x s) - Θ) = ∑ i, v s i • Φ i - Y)
  (hU : ∀ a, IsUnit (algebraMap F A a - Θ)) {W : ι → A × M} (hW : ∀ s, W s = (W0 s, 0))
  (hT : Tr x T) {m : ℕ} (hc : T.card = κ + m)
include hWm hU hW
lemma W_sum {l} (a : l ∈ dual x κ T) :
    ∑ s, l s • W s = (-Ring.inverse (aeval Θ (Z x T)) * Dl Θ Φ Y (pg x v T l), 0) := by
  rw [Dl_pg hWm a.1, ← mul_assoc, neg_mul_neg, Ring.inverse_mul_cancel _ (Z_unit hU), one_mul]
  ext <;> simp [hW, Prod.fst_sum, Prod.snd_sum]
lemma ker_iff {l} (a : l ∈ dual x κ T) : ∑ s, l s • W s = 0 ↔ pg x v T l ∈ KD0 F Θ Φ Y := by
  rw [W_sum hWm hU hW a, Prod.mk_eq_zero, (Z_unit hU).ringInverse.neg.mul_right_eq_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
include hT hc
lemma RankTwoOn.rk (k : RankTwoOn x v κ W T) : Rk2 (Lv x v κ T (KD0 F Θ Φ Y) m) :=
  let ⟨_, a, _, a', b, b', c⟩ := k
  ⟨_, ⟨pg_Vs hc a, (ker_iff hWm hU hW a).1 b⟩, _, ⟨pg_Vs hc a', (ker_iff hWm hU hW a').1 b'⟩, c⟩
lemma mem_I {a} (h : a ∈ Vs x v κ T m) :
    ((-Ring.inverse (aeval Θ (Z x T)) * Dl Θ Φ Y a, 0) : A × M) ∈ I x κ W T := by
  obtain ⟨l, l1, rfl⟩ := (pg_onto hT hc).2 a h
  exact ⟨l, l1, (Fintype.linearCombination_apply _ _ _).trans (W_sum hWm hU hW l1)⟩
lemma Cl.clean {γ : A × M →ₗ[F] G} (h : Cl Θ γ) (k : ∀ b ∈ I x κ W T, γ b = 0) :
    Clean x v κ T m ⊤ (KD0 F Θ Φ Y) := fun U u1 u2 a ha => by
  let f := LinearMap.mulLeft F (-Ring.inverse (aeval Θ (Z x T))) ∘ₗ DlL (F := F) Θ Φ Y
  have := h (U.map f) (by
    rintro _ ⟨a, h, rfl⟩
    obtain ⟨u, p, q⟩ := u2 a h
    refine ⟨_, q, ?_⟩
    rw [map_sub]
    show _ * Dl Θ Φ Y _ - _ * Dl Θ Φ Y u = Θ * (_ * Dl Θ Φ Y a)
    rw [p, Dl_smul, aeval_X]; ring) (by rintro _ ⟨a, h, rfl⟩; exact k _ (mem_I hWm hU hW hT hc (u1 h).1))
  exact (Z_unit hU).ringInverse.neg.mul_right_eq_zero.1 (this.le ⟨a, ha, rfl⟩)

lemma DU_mem {c : PG F R} (c0 : c ∈ KD0 F Θ Φ Y) {f : F[X]} (f0 : f ≠ 0)
    (hf : f • c ∈ Submodule.span F[X] (Lv x v κ T (KD0 F Θ Φ Y) m : Set _)) (g : Dual F (A × M))
    {z} (z1 : z ∈ degreeLT F κ) (z2 : ∀ s ∈ T, z.eval (x s) = g (W s)) :
    g ∈ DU x κ W (Np Φ Y c /ₘ (X - C Θ)) c.1 T := by
  refine ⟨z, z1, ?_, z2⟩
  set g1 := g ∘ₗ LinearMap.inl F A M
  have : ∀ a ∈ Submodule.span F[X] (Lv x v κ T (KD0 F Θ Φ Y) m : Set (PG F R)),
      ∃ G, (X - C Θ) * G = Np Φ Y a ∧ cm g1 G = z * a.1 := fun a h => by
    induction h using Submodule.span_induction with
    | zero => exact ⟨0, by simp [Np], by simp [cm]⟩
    | add a b _ _ p q =>
      obtain ⟨G, p1, p2⟩ := p; obtain ⟨G', q1, q2⟩ := q
      refine ⟨G + G', by rw [mul_add, p1, q1]; simp [Np, mul_add, sum_add_distrib]; ring, ?_⟩
      rw [Prod.fst_add, mul_add, ← p2, ← q2]; ext n; simp [cm_coeff]
    | smul t a _ p =>
      obtain ⟨G, p1, p2⟩ := p
      exact ⟨t.map (algebraMap F A) * G, by rw [Np_smul, mul_left_comm, p1], by
        rw [cm_mul, p2, mul_left_comm]; rfl⟩
    | mem a h =>
      have e := Np_div h.2
      refine ⟨_, e, sub_eq_zero.1 (eq_zero_of_degree_lt_of_eval_index_eq_zero T hT
        ((degree_lt_iff_coeff_zero _ _).2 fun n hn => ?_) fun s hs => ?_)⟩
      · rw [coeff_sub, cm_coeff, coeff_divByMonic_X_sub_C, sum_eq_zero, map_zero, coeff_mul, sum_eq_zero, sub_zero]
        · intro p hp
          have := mem_antidiagonal.1 hp
          by_cases c : κ ≤ p.1
          · rw [(degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 z1) _ c, zero_mul]
          · rw [h.1.1 _ (by omega), mul_zero]
        · intro i hi
          have := (mem_Icc.1 hi).1
          simp [Np, h.1.1 i (by omega), fun r => h.1.2.1 r i (by omega)]
      · have := congrArg (eval (algebraMap F A (x s))) e
        rw [eval_mul, eval_sub, eval_X, eval_C] at this
        have k : (Np Φ Y a /ₘ (X - C Θ)).eval (algebraMap F A (x s)) = a.1.eval (x s) • W0 s := by
          refine (hU (x s)).mul_left_cancel (this.trans ?_)
          rw [mul_smul_comm, mul_comm _ (W0 s), hWm]
          simp only [Np, eval_mul, eval_sub, eval_finsetSum, eval_C, eval_map_algebraMap,
            aeval_algebraMap_apply_eq_algebraMap_eval, ← h.1.2.2 s hs, map_mul, Algebra.smul_def, mul_sub,
            mul_sum]
          congr 1
          · exact sum_congr rfl fun i _ => by ring
          · ring
        rw [eval_sub, cm_eval, k, map_smul, eval_mul, z2 s hs, hW, smul_eq_mul, mul_comm]
        exact sub_self _
  obtain ⟨G, p1, p2⟩ := this _ hf
  rw [Np_smul, ← Np_div c0, mul_left_comm] at p1
  rw [(monic_X_sub_C Θ).isRegular.left p1, cm_mul] at p2
  exact mul_left_cancel₀ f0 (p2.trans (mul_left_comm _ _ _))

end SampledLists
