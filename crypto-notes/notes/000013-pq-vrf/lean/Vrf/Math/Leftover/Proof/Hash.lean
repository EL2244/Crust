import Vrf.Math.Leftover.Proof.General
import Common.Tools.StatDistBind
/-! The classical lemma and subset sums. -/
namespace Vrf.Leftover.Proof
open Classical Common Finset
open scoped ENNReal
variable {X S : Type}

theorem clash_eq (p : PMF X) (s : X → S) (z : S) :
    clash p 1 (fun x x' => s x = z ∧ s x' = z ∧ x' = x) = ∑' x, p x ^ 2 * ind (s x = z) := by
  refine tsum_congr fun x => ?_
  have (x' : X) : ind (s x = z ∧ s x' = z ∧ x' = x) = ind (s x = z) * ind (x' = x) := by
    rw [← ind_and]; exact ind_congr ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2 ▸ h.1, h.2⟩⟩
  simp only [this, Pi.one_apply, one_mul, mean_mul, mean_ind_eq]; ring

theorem hashSide : HashSide := fun A X Y S _ _ κ H p s ω hu => by
  haveI : NeZero (Fintype.card Y) := ⟨Fintype.card_ne_zero⟩
  letI : AddCommGroup Y := (Fintype.equivFin Y).addCommGroup
  have g := general A X S Y ⊤ κ H p 1 s ω (fun x x' => x' = x) (fun _ => le_rfl) fun x _ x' _ h => by
    rw [Flat, ← mean_ind_eq, mean_map, ← mean_ind_set]
    simp only [sub_eq_zero, mean_ind, AddSubgroup.coe_top, Set.mem_univ, ind_pos, mean_const]
    rw [Fintype.card_congr AddSubgroup.topEquiv.toEquiv]
    exact (mul_le_mul' le_rfl (hu _ _ (Ne.symm h))).trans (ENNReal.mul_inv_le_one _)
  have e (a) : (p.bind fun x => (unif (⊤ : AddSubgroup Y)).map fun k : (⊤ : AddSubgroup Y) => (s x, H a x + k)) =
      keyed (p.map s) fun _ => unif Y := ext_mean fun φ => by
    simp only [keyed, mean_bind, mean_map]
    exact mean_congr _ fun x _ => mean_unif_congr (AddSubgroup.topEquiv.toEquiv.trans (Equiv.addLeft (H a x))) fun y => φ (s x, y)
  simp only [(tests X S Y ⊤ p 1 s _ (fun _ _ => 0) fun _ _ => zero_le).2.2, e, clash_eq] at g
  refine g.trans_eq (congrArg _ ?_)
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (s x) fun z hz => by simp [ind_neg hz.symm], ind_pos rfl, mul_one]

theorem collision_le_one (p : PMF X) : collision p ≤ 1 :=
  (ENNReal.tsum_le_tsum fun x => by rw [sq]; exact mul_le_of_le_one_right' (p.coe_le_one x)).trans p.tsum_coe.le

theorem hash_lemma : Hash := fun A X Y _ _ κ H p hu => by
  intro D ε
  have h := hashSide A X Y Unit κ H p (fun _ => ()) (PMF.pure ()) hu
  have e (a) : excess (p.map fun x => ((), H a x)) (keyed (p.map fun _ => ()) fun _ => unif Y) = D a := by
    simp only [D]
    rw [← excess_map_injective _ (unif Y) (Prod.mk_right_injective ()), PMF.map_comp]
    congr 1
    exact ext_mean fun φ => by simp only [keyed, mean_bind, mean_map, mean_const]
  simp only [e, PMF.pure_apply_self, div_one] at h
  have t : collision p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (collision_le_one p)
  have m : mean κ D ≤ .ofReal ε := by simpa [ε] using mean_le_sqrt (ENNReal.mul_ne_top (by simp) t) h
  refine ⟨h, m, (statDist_le_iff (by positivity)).2 ((excess_bind_right ..).trans ((mean_mono _ fun a _ => excess_map ..).trans m))⟩

theorem subset_universal (G : Type) [AddCommGroup G] [Fintype G] (M : ℕ) : Universal (unif (Fin M → G)) subsetSum := fun u u' h => by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [← mean_ind, unif_pi, mean_each_update _ i, mean_comm]
  refine mean_le _ fun t _ => ?_
  have e (w : Fin M → Bool) (a : G) : subsetSum (Function.update t i a) w = (if w i then a else 0) + ∑ n ∈ univ.erase i, if w n then t n else 0 := by
    rw [subsetSum, ← add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact sum_congr rfl fun n hn => by rw [Function.update_of_ne (ne_of_mem_erase hn)]
  simp only [e]
  generalize (∑ n ∈ univ.erase i, if u n then t n else 0) = c
  generalize (∑ n ∈ univ.erase i, if u' n then t n else 0) = c'
  rw [← unif_apply (if u i then c' - c else c - c'), ← mean_ind_eq]
  refine mean_mono _ fun a _ => ind_mono ?_
  cases h1 : u i <;> cases h2 : u' i <;> simp_all [eq_sub_iff_add_eq]

theorem subsets : Subsets := fun G _ _ M => by
  intro D
  have c : collision (unif (Fin M → Bool)) = (2 ^ M)⁻¹ := by
    have : (2 ^ M : ℝ≥0∞) ≠ 0 ∧ (2 ^ M : ℝ≥0∞) ≠ ⊤ := by simp
    simp [collision, sq, ← mul_assoc, ENNReal.mul_inv_cancel this.1 this.2]
  obtain ⟨h1, h2, -⟩ := hash_lemma _ _ _ _ _ (unif (Fin M → Bool)) (subset_universal G M)
  rw [c] at h1 h2
  refine ⟨subset_universal G M, h1, by simpa [div_eq_mul_inv] using h2, fun b hb => ?_⟩
  have := (forms _ _ _ _ h1).2.2 b (by
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
    exact_mod_cast hb)
  rw [mean_mul] at this
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 (this.trans_eq ?_)
  rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
end Vrf.Leftover.Proof
