import MaskedHiding.MultilinearRank
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Finite k] [Finite K]

theorem eqv_zero {n : ℕ} (b : Fin n → Bool) :
    ((unif (Fin n → K)).Pr fun r => eqv r b = 0) ≤ n * (Nat.card K : ℝ)⁻¹ := by
  have := Pr_ex (unif (Fin n → K)) (fun j r => r j = if b j then 0 else 1) fun j =>
    ((Pr_coord j fun x : K => x = if b j then 0 else 1).trans (Pr_eq _)).le
  rw [Nat.card_fin] at this
  refine (Pr_le _ fun r hr => ?_).trans this
  obtain ⟨j, -, hj⟩ := prod_eq_zero_iff.mp hr
  refine ⟨j, ?_⟩
  split_ifs at hj ⊢
  · exact hj
  · exact (sub_eq_zero.mp hj).symm

theorem T1_fail (i₀ : Fin 20 → Bool) :
    ((unif ((Fin 20 → K) × K)).Pr fun c => ¬ T1 i₀ c.1 c.2) ≤ 22 * (Nat.card K : ℝ)⁻¹ := by
  have a := (Pr_fst (β := K) fun r : Fin 20 → K => eqv r i₀ = 0).le.trans (eqv_zero i₀)
  have b := fun v : K => ((Pr_snd (α := Fin 20 → K) fun z : K => z = v).trans (Pr_eq v)).le
  refine (Pr_le_or _ (fun c hc => ?_) a ((Pr_or _ _ _).trans (add_le_add (b 0) (b 1)))).trans
    (le_of_eq (by push_cast; ring))
  unfold T1 at hc; tauto

/-- interpolation: monic X_c of degree c reach any values at t distinct points -/
theorem interp {k ι : Type} [Field k] [Fintype ι] {t : ℕ} (X : ℕ → Polynomial k) (hm : ∀ c, (X c).Monic)
    (hd : ∀ c, (X c).natDegree = c) (pt : Fin t → k) (hp : Function.Injective pt) (idx : ι → ℕ)
    (hi : ∀ n < t, ∃ c, idx c = n) (a : Fin t → k) :
    ∃ h : ι → k, ∀ i, ∑ c, h c * (X (idx c)).eval (pt i) = a i := by
  choose g hg using hi
  have d := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde pt (fun j : Fin t => X j)
    (fun j => hd j) fun j => hm j
  have u : IsUnit (Matrix.of fun i j : Fin t => (X j).eval (pt i)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← d, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hp
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr u a
  refine ⟨fun c => ∑ j : Fin t, if g j j.2 = c then v j else 0, fun i => ?_⟩
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm, ← hv]
  simp [hg, Matrix.mulVec, dotProduct, mul_comm]

def Onto {t s m : ℕ} (val : Fin t → Low → k) (con : Fin s → Fin 2 → k) (η : Fin s → Pin K m) : Prop :=
  ∀ (a : Fin t → k) (b : Fin s → K), ∃ h : Low → k,
    (∀ i, ∑ c, h c * val i c = a i) ∧ ∀ j, ∑ c, h c • pinW (con j) (η j) c = b j

theorem onto_fail (hk : Nat.card k = 2 ^ 32) (hK : Nat.card K = 2 ^ 128) {t m : ℕ}
    (val : Fin t → Low → k) (hv : ∀ a : Fin t → k, ∃ h : Low → k, ∀ i, ∑ c, h c * val i c = a i) :
    ∀ (s : ℕ), t + 4 * s ≤ 129 → ∀ con : Fin s → Fin 2 → k,
    ((unif (Fin s → Pin K m)).Pr fun η => ¬ Onto val con η)
      ≤ s * (29.01 / 2 ^ 96 + m * (Nat.card K : ℝ)⁻¹)
  | 0, _, con => (Pr_false _ fun η h => h fun a b =>
      (hv a).imp fun h hh => ⟨hh, fun j => j.elim0⟩).le.trans (by simp)
  | s + 1, hs, con => by
    have hn : finrank k K = 4 := rank_of_card (by norm_num) hk hK
    rw [Pr_cons]; push_cast; rw [add_mul, one_mul]
    refine (E_le_bad _ (by positivity) (fun _ => Pr_le_one _ _) fun η hη => ?_).trans
      (add_le_add (onto_fail hk hK val hv s (by omega) (Fin.tail con)) le_rfl)
    rw [not_not] at hη
    let sg : Fin 2 → Bool := fun i => decide (con 0 i ≠ 0)
    have hsg : eqv (fun i => algebraMap k K (con 0 i)) sg ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => by by_cases c : con 0 i = 0 <;> simp [sg, c]
    let ex : ((Fin 8 → Bool) → k) →ₗ[k] (Low → k) :=
      LinearMap.pi fun c => if c.1 = sg then LinearMap.proj c.2 else 0
    let Φ : (Low → k) →ₗ[k] (Fin t → k) × (Fin s → K) :=
      (LinearMap.pi fun i => Fintype.linearCombination k (val i)).prod
        (LinearMap.pi fun j => Fintype.linearCombination k (pinW (Fin.tail con j) (η j)))
    have hG : 256 ≤ finrank k (LinearMap.ker (Φ ∘ₗ ex)) + 125 := by
      have a := (Φ ∘ₗ ex).finrank_range_add_finrank_ker
      have b := (LinearMap.range (Φ ∘ₗ ex)).finrank_le
      simp [finrank_pi_fintype, hn] at a b; omega
    have a := (Pr_fst (β := (Fin m → K) × K) _).le.trans (span_map_full_prob hk hK _ hG)
    have b := (Pr_snd (α := Fin 8 → K) _).le.trans ((Pr_fst (β := K) _).le.trans
      (eqv_zero (K := K) (n := m) fun _ => false))
    refine Pr_le_or _ (fun y hy => ?_) a b
    by_contra hc
    rw [not_or, not_not] at hc
    refine hy fun a b => ?_
    obtain ⟨h, h1, h2⟩ := hη a (Fin.tail b)
    obtain ⟨g, g1, g2⟩ := hc.1.ge (Submodule.mem_top (x := (b 0 - ∑ c, h c • pinW (con 0) y c) /
      (eqv (fun i => algebraMap k K (con 0 i)) sg * eqv y.2.1 fun _ => false)))
    have g3 : Φ (ex g) = 0 := g1
    have g4 : ∑ c, ex g c • pinW (con 0) y c = mlv y.1 g *
        (eqv (fun i => algebraMap k K (con 0 i)) sg * eqv y.2.1 fun _ => false) := by
      rw [Fintype.sum_prod_type, sum_eq_single sg, mlv_apply, sum_mul]
      · exact sum_congr rfl fun c _ => by simp [ex, pinW, Algebra.smul_def, mul_assoc]
      · intro b _ hb; simp [ex, hb]
      · simp
    refine ⟨h + ex g, fun i => ?_, fun j => ?_⟩
    · have : ∑ c, ex g c * val i c = 0 := congrFun (congrArg Prod.fst g3) i
      simp only [Pi.add_apply, add_mul, sum_add_distrib, h1, this, add_zero]
    · simp only [Pi.add_apply, add_smul, sum_add_distrib]
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero, g4, g2, div_mul_cancel₀ _ (mul_ne_zero hsg hc.2)]; ring
      · have : ∑ c, ex g c • pinW (con j.succ) (η j) c = 0 := congrFun (congrArg Prod.snd g3) j
        rw [Fin.cons_succ, this, add_zero]; exact h2 j

theorem T4_fail (hk : Nat.card k = 2 ^ 32) (hK : Nat.card K = 2 ^ 128) {t m : ℕ} (ht : t ≤ 63)
    (hm : m ≤ 11) (val : Fin t → Low → k)
    (hv : ∀ a : Fin t → k, ∃ h : Low → k, ∀ i, ∑ c, h c * val i c = a i) (con : Fin 14 → Fin 2 → k) :
    ((unif (Fin 14 → Pin K m)).Pr fun η => ¬ T4 val con η)
      ≤ 14 * (29.01 / 2 ^ 96) + 168 * (Nat.card K : ℝ)⁻¹ := by
  have b := Pr_ex (unif (Fin 14 → Pin K m)) (fun j η => (η j).2.2 = 1) fun j =>
    ((Pr_coord j fun x : Pin K m => x.2.2 = 1).trans ((Pr_snd fun x : (Fin m → K) × K => x.2 = 1).trans
      ((Pr_snd fun x : K => x = 1).trans (Pr_eq _)))).le
  refine (Pr_le_or _ (fun η h => ?_) (onto_fail hk hK val hv 14 (by omega) con) b).trans ?_
  · by_contra hc
    rw [not_or, not_not, not_exists] at hc
    exact h hc
  · have : (m : ℝ) * (Nat.card K : ℝ)⁻¹ ≤ 11 * (Nat.card K : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    rw [Nat.card_fin]; push_cast; linarith
end MaskedHiding
