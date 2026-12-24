import CompiledKnowledge
import PolyMultipliers.MainStatementBridges
import PolyMultipliers.ListCorollary
/-! The one-table lemma, for d_0 = 2. -/
open Polynomial Finset PolyMultLevels
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {B K W Ch Γ : Type} [Field B] [Field K] [Algebra B K] [Finite B] [Fintype W] [Fintype Ch]
  {Dom : Finset B} {k r n₁ n' : ℕ}

/-- where all rows agree with the table -/
noncomputable def Agr (U : W → Unit → Dom → B) (f : Table B (W × Unit) k) : Finset Dom :=
  {x | ∀ i, ev (f i : B[X]) x = U i.1 i.2 x}

/-- at most one table agrees with the rows on n₁ points of S -/
def One (k n₁ : ℕ) (U : W → Unit → Dom → B) (S : Finset Dom) : Prop :=
  ∀ f f' : Table B (W × Unit) k, n₁ ≤ #(S ∩ Agr U f) → n₁ ≤ #(S ∩ Agr U f') → f = f'

lemma tab_eq {U : W → Unit → Dom → B} {f f' : Table B (W × Unit) k} {T : Finset Dom} (hT : k ≤ #T)
    (h : T ⊆ Agr U f) (h' : T ⊆ Agr U f') : f = f' := funext fun i => Subtype.ext (sub_eq_zero.1
  (eq_zero_of_ev (deg_lt_mono (deg_sub_lt (mem_degreeLT.1 (f i).2) (mem_degreeLT.1 (f' i).2)) hT)
    fun x hx => by rw [ev_sub, (mem_filter.1 (h hx)).2, (mem_filter.1 (h' hx)).2, sub_self]))

/-- **One table**, with n₀ = max(0, 2 n₁ - n') ≤ k -/
theorem one_table {Xb : Fin (r + 1) → K[X]} (hX : IsBasis Xb) {cls : Fin (r + 1) → Γ}
    {z : Ch → Fin 1 → W → K[X]} (hz : ∀ χ a i, (z χ a i).degree < (r + 1 : ℕ)) {p : ℝ}
    (hp : SpreadBound B z Xb cls 1 (r + 1) p) (h1 : k + r ≤ n₁) (h0 : 2 * n₁ - n' ≤ k) :
    FirstRound (Dom := Dom) {0} z (k + r) 0 (fun U S => #S ≤ n' → One k n₁ U S)
      (p * (#Dom).choose (2 * n₁ - n') * (#Dom).choose (k - (2 * n₁ - n')) ^ 2 /
        (n₁ - (2 * n₁ - n')).choose (k - (2 * n₁ - n')) ^ 2) := by
  rintro _ rfl U
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * n₁ - n' := ⟨_, rfl⟩
  rw [← hm] at h0 ⊢
  have : Finite (degreeLT B k) := Finite.of_equiv _ (degreeLTEquiv B k).toEquiv.symm
  have := Fintype.ofFinite (Table B (W × Unit) k)
  obtain ⟨Ps, hP⟩ : ∃ Ps : Finset (Table B (W × Unit) k × Table B (W × Unit) k), ∀ q, q ∈ Ps ↔ q.1 ≠ q.2 ∧
    n₁ ≤ #(Agr U q.1) ∧ n₁ ≤ #(Agr U q.2) ∧ m ≤ #(Agr U q.1 ∩ Agr U q.2) :=
    ⟨univ.filter _, fun q => mem_filter.trans (and_iff_right (mem_univ q))⟩
  have cnt : #Ps * ((n₁ - m).choose (k - m) * (n₁ - m).choose (k - m)) ≤ #(powersetCard m (univ : Finset Dom) ×ˢ
      powersetCard (k - m) (univ : Finset Dom) ×ˢ powersetCard (k - m) (univ : Finset Dom)) * 1 := by
    refine card_mul_le_card_mul (fun q J => (J.1 ⊆ Agr U q.1 ∧ J.2.1 ⊆ Agr U q.1 \ J.1) ∧
      J.1 ⊆ Agr U q.2 ∧ J.2.2 ⊆ Agr U q.2 \ J.1) (fun q hq => ?_) fun J hJ => card_le_one.2 fun q a q' b => ?_
    · obtain ⟨-, a, b, c⟩ := (hP q).1 hq
      obtain ⟨J, j1, j2⟩ := exists_subset_card_eq c
      obtain ⟨j3, j4⟩ := subset_inter_iff.1 j1
      refine le_trans ?_ (card_le_card (s := {J} ×ˢ powersetCard (k - m) (Agr U q.1 \ J) ×ˢ
        powersetCard (k - m) (Agr U q.2 \ J)) fun x hx => ?_)
      · simp only [card_product, card_singleton, one_mul, card_powersetCard, card_sdiff_of_subset j3,
          card_sdiff_of_subset j4, j2]
        gcongr
      · simp only [mem_product, mem_singleton, mem_powersetCard, mem_bipartiteAbove, subset_univ,
          true_and] at hx ⊢
        obtain ⟨rfl, x1, x2⟩ := hx
        exact ⟨⟨j2, x1.2, x2.2⟩, ⟨j3, x1.1⟩, j4, x2.1⟩
    · simp only [mem_product, mem_powersetCard, mem_bipartiteBelow] at hJ a b
      have key : ∀ {f f' : Table B (W × Unit) k} {A : Finset Dom}, #A = k - m → J.1 ⊆ Agr U f ∧
          A ⊆ Agr U f \ J.1 → J.1 ⊆ Agr U f' ∧ A ⊆ Agr U f' \ J.1 → f = f' := fun c a b => tab_eq
        (by rw [card_union_of_disjoint (subset_sdiff.1 a.2).2]; omega)
        (union_subset (subset_sdiff.1 a.2).1 a.1) (union_subset (subset_sdiff.1 b.2).1 b.1)
      exact Prod.ext (key hJ.2.1.2 a.2.1 b.2.1) (key hJ.2.2.2 a.2.2 b.2.2)
  refine (Pr_mono fun χ h => ?_).trans ((Pr_union Ps (fun q χ => ∑ i, z χ 0 i * ((q.1 (i, ()) : B[X]) -
    q.2 (i, ())).map (algebraMap B K) = 0) (ε := p) fun q hq => ?_).trans ?_)
  · by_contra hc
    refine h fun g hg S hS _ hn f f' a b => by_contra fun hf => hc ⟨(f, f'), (hP _).2 ⟨hf,
      a.trans (card_le_card inter_subset_right), b.trans (card_le_card inter_subset_right), ?_⟩, ?_⟩
    · have := card_union_add_card_inter (S ∩ Agr U f) (S ∩ Agr U f')
      have := card_le_card (union_subset (inter_subset_left (s₂ := Agr U f)) (inter_subset_left (s₁ := S) (s₂ := Agr U f')))
      have := card_le_card (inter_subset_inter (inter_subset_right (s₁ := S) (s₂ := Agr U f))
        (inter_subset_right (s₁ := S) (s₂ := Agr U f')))
      dsimp only; omega
    · have e : ∀ f : Table B (W × Unit) k, n₁ ≤ #(S ∩ Agr U f) →
          ∑ i, z χ 0 i * (f (i, ()) : B[X]).map (algebraMap B K) = g 0 () := fun f a => sub_eq_zero.1
        (eq_zero_of_ev (deg_lt_mono (deg_sub_lt (deg_sum_lt _ fun i _ => deg_mul_lt (natDegree_le_pred
          (hz χ 0 i)) (degree_map_le.trans_lt (mem_degreeLT.1 (f _).2)) le_rfl) (hg 0 ())) (h1.trans a))
          fun x hx => by
            have h2 : ev (g 0 ()) x = ∑ i, ev (z χ 0 i) x * algebraMap B K (U i () x) := by
              simpa [agree, Unique.forall_iff] using hS (mem_inter.1 hx).1
            simp [ev_sum, ev_map, h2, (mem_filter.1 (mem_inter.1 hx).2).2])
      simp only [Polynomial.map_sub, mul_sub, sum_sub_distrib, e f a, e f' b, sub_self]
  · obtain ⟨⟨i, _⟩, hi⟩ := Function.ne_iff.1 ((hP q).1 hq).1
    have d0 : (q.1 (i, ()) : B[X]) - q.2 (i, ()) ≠ 0 := sub_ne_zero.2 (Subtype.coe_ne_coe.2 hi)
    have d1 := deg_sub_lt (mem_degreeLT.1 (q.1 (i, ())).2) (mem_degreeLT.1 (q.2 (i, ())).2)
    obtain ⟨d, hd⟩ : ∃ d : W → B[X], ∀ i, (q.1 (i, ()) : B[X]) - q.2 (i, ()) = d i := ⟨_, fun _ => rfl⟩
    simp only [hd] at d0 d1 ⊢
    have ac : ∀ ψ : W → K[X], (∀ i, (ψ i).degree < (r + 1 : ℕ)) → ∀ x : Fin (k + r), act (Matrix.of
        fun (x : Fin (k + r)) (p : W × Fin (r + 1)) => (X ^ (p.2 : ℕ) * d p.1).coeff x) ψ x =
        (∑ i, ψ i * (d i).map (algebraMap B K)).coeff x := fun ψ h x => by
      rw [act, Fintype.sum_prod_type, finsetSum_coeff]
      refine sum_congr rfl fun i _ => ?_
      conv_rhs => rw [(ψ i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (natDegree_le_pred (h i))),
        sum_range, sum_mul, finsetSum_coeff]
      exact sum_congr rfl fun j _ => by
        rw [mul_assoc, coeff_C_mul, Algebra.smul_def, mul_comm, Matrix.of_apply, ← coeff_map,
          Polynomial.map_mul, Polynomial.map_pow, map_X]
    refine (Pr_mono fun χ h a => _root_.funext fun x => ?_).trans (hp.2 _ (Matrix.of
      fun (x : Fin (k + r)) (p : W × Fin (r + 1)) => (X ^ (p.2 : ℕ) * d p.1).coeff x)
      ⟨fun j => Pi.single i (Xb j), cls,
      fun j l => ?_, by simp, Fintype.linearIndependent_iff.2 fun c hc => ?_⟩ 0)
    · rw [Subsingleton.elim a 0, ac _ (hz χ 0), h]; rfl
    · by_cases h : l = i
      · simp only [h, Pi.single_eq_same]; exact Submodule.subset_span ⟨_, rfl, rfl⟩
      · simp [h]
    · have dg := deg_sum_lt univ fun j _ => (degree_smul_le (c j) _).trans_lt (hX.2 j)
      refine Fintype.linearIndependent_iff.1 hX.1 c ((mul_eq_zero.1 (Polynomial.ext fun x => ?_)).resolve_right
        (Polynomial.map_ne_zero (f := algebraMap B K) d0))
      by_cases hx : x < k + r
      · have := congrFun hc ⟨x, hx⟩
        simp only [Finset.sum_apply, Pi.smul_apply, ac _ (mem_Pd.1 (single_Pd i (hX.2 _)))] at this
        simpa [Pi.single_apply, sum_mul] using this
      · exact coeff_eq_zero_of_degree_lt (deg_mul_lt (natDegree_le_pred dg) (degree_map_le.trans_lt d1)
          (by omega))
  · have := Nat.choose_pos (show k - m ≤ n₁ - m by omega)
    simp only [card_product, card_powersetCard, card_univ, Fintype.card_coe, mul_one, ← sq] at cnt
    rw [le_div_iff₀ (by positivity), mul_comm _ p, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cnt) hp.1
#print axioms one_table
end ShortAgreementSets
