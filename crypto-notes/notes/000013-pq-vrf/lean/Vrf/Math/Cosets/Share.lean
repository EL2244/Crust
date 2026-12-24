import Common.Tools.Product
import Vrf.Math.Cosets.Statement
/-! # Shares of cosets, and boxes -/
noncomputable section
namespace Vrf.Math.Cosets
open Common Finset
open scoped ENNReal
variable {q : ℕ} [NeZero q] {m : ℕ}

theorem le_share (S : Set (ZMod q)) (r : ZMod q) : mean (unif (ZMod q)) (fun y => ind (r + m * y ∈ S)) ≤ share m S := by
  rw [mean_ind]; exact le_iSup (fun r => (unif (ZMod q)).toOuterMeasure {y | r + m * y ∈ S}) r
theorem share_le {S : Set (ZMod q)} {ρ : ℝ≥0∞} (h : ∀ r, mean (unif (ZMod q)) (fun y => ind (r + m * y ∈ S)) ≤ ρ) :
    share m S ≤ ρ := iSup_le fun r => by rw [← mean_ind]; exact h r
theorem share_le_one (S : Set (ZMod q)) : share m S ≤ 1 := share_le fun _ => mean_ind_le_one ..
theorem share_mono {S T : Set (ZMod q)} (h : S ⊆ T) : share m S ≤ share m T :=
  share_le fun r => (mean_ind_mono _ fun _ _ k => h k).trans (le_share T r)
theorem share_union (S T : Set (ZMod q)) : share m (S ∪ T) ≤ share m S + share m T :=
  share_le fun r => (mean_ind_or_le ..).trans (add_le_add (le_share S r) (le_share T r))
theorem share_biUnion {ι : Type} (s : Finset ι) (S : ι → Set (ZMod q)) :
    share m {y | ∃ i ∈ s, y ∈ S i} ≤ ∑ i ∈ s, share m (S i) :=
  share_le fun r => (mean_ind_exists_le ..).trans (sum_le_sum fun i _ => le_share (S i) r)
theorem share_shift (o : ZMod q) (S : Set (ZMod q)) : share m {y | o + y ∈ S} ≤ share m S :=
  share_le fun r => by simpa [add_assoc] using le_share (m := m) S (o + r)

theorem mean_unif_prod_pi {τ α : Type} [Fintype τ] [DecidableEq τ] [Fintype α] [Nonempty α] (g : τ → α → ℝ≥0∞) :
    mean (unif (τ → α)) (fun w => ∏ j, g j (w j)) = ∏ j, mean (unif α) (g j) := by
  simp only [mean, ← Subgaussian.tsum_pi, prod_mul_distrib, unif_apply]
  simp [ENNReal.inv_pow]
theorem ind_forall {τ : Type} [Fintype τ] (p : τ → Prop) : ind (∀ j, p j) = ∏ j, ind (p j) := by
  by_cases h : ∀ j, p j
  · simp [ind_pos, h]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [ind_neg h, prod_eq_zero (mem_univ j) (ind_neg hj)]
/-- If the law of `f`, given `v`, does not change when multiples of `m` are added, then `f` lies in a box that depends on `v`
with a chance of at most the product of the shares. -/
theorem box_of_invariant {Ω V τ : Type} [Fintype τ] (p : PMF Ω) (v : Ω → V) (f : Ω → τ → ZMod q)
    (inv : ∀ w : τ → ZMod q, p.map (fun ω => (v ω, fun j => f ω j + m * w j)) = p.map fun ω => (v ω, f ω))
    (S : V → τ → Set (ZMod q)) (ρ : τ → ℝ≥0∞) (h : ∀ a j, share m (S a j) ≤ ρ j) :
    p.toOuterMeasure {ω | ∀ j, f ω j ∈ S (v ω) j} ≤ ∏ j, ρ j := by
  classical
  have step (w : τ → ZMod q) : mean p (fun ω => ind (∀ j, f ω j ∈ S (v ω) j)) =
      mean p fun ω => ind (∀ j, f ω j + m * w j ∈ S (v ω) j) := by
    simpa using congrArg (mean · fun a : V × (τ → ZMod q) => ind (∀ j, a.2 j ∈ S a.1 j)) (inv w).symm
  rw [← mean_ind, ← mean_const (unif (τ → ZMod q)) (mean p _), mean_congr _ fun w _ => step w, mean_comm]
  refine mean_le _ fun ω _ => ?_
  simp only [ind_forall]
  rw [mean_unif_prod_pi fun j y => ind (f ω j + m * y ∈ S (v ω) j)]
  exact prod_le_prod' fun j _ => (le_share ..).trans (h ..)

/-- An interval of at most k·m residues holds at most k of the n residues in a coset of m·(Z/mn). -/
theorem share_interval_le {m n k w : ℕ} [NeZero (m * n)] (lo : ℤ) (hw : w ≤ k * m) :
    share m (interval (m * n) lo w) ≤ k / n := by
  have hm : 0 < m := Nat.pos_of_mul_pos_right (Nat.pos_of_neZero (m * n))
  have hn : 0 < n := Nat.pos_of_mul_pos_left (Nat.pos_of_neZero (m * n))
  refine share_le fun r => (mean_unif_set {y | r + m * y ∈ interval (m * n) lo w} (k * m) ?_).trans_eq ?_
  · choose! N hN using fun (y : ZMod (m * n)) (h : r + m * y ∈ interval (m * n) lo w) => h
    have := Set.encard_le_encard_of_injOn (s := {y | r + m * y ∈ interval (m * n) lo w})
      (t := (range k ×ˢ range m : Finset (ℕ × ℕ))) (f := fun y => (((N y - lo) / m).toNat, y.val / n)) ?_ ?_
    · rwa [Set.encard_coe_eq_coe_finsetCard, card_product, card_range, card_range] at this
    · intro y hy
      obtain ⟨h1, h2, -⟩ := hN y hy
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨?_, Nat.div_lt_of_lt_mul (mul_comm m n ▸ y.val_lt)⟩
      have : (N y - lo) / m < k := Int.ediv_lt_of_lt_mul (by omega) (by have : (w : ℤ) ≤ k * m := by exact_mod_cast hw
                                                                        omega)
      have : 0 ≤ (N y - lo) / m := Int.ediv_nonneg (by omega) (by omega)
      omega
    · intro y hy y' hy' e
      obtain ⟨h1, -, h3⟩ := hN y hy
      obtain ⟨h1', -, h3'⟩ := hN y' hy'
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have p : 0 ≤ (N y - lo) / m := Int.ediv_nonneg (by omega) (by omega)
      have p' : 0 ≤ (N y' - lo) / m := Int.ediv_nonneg (by omega) (by omega)
      have e1 : (N y - lo) / m = (N y' - lo) / m := by omega
      have c : ((m * n : ℕ) : ℤ) ∣ N y - N y' - m * (y.val - y'.val) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [← h3, ← h3', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      have c1 : (N y' - lo) % m = (N y - lo) % m := (Int.modEq_iff_dvd.2 (by
        have := dvd_add ((by push_cast; exact dvd_mul_right .. : (m : ℤ) ∣ (m * n : ℕ)).trans c) (dvd_mul_right (m : ℤ) ((y.val : ℤ) - y'.val))
        rwa [sub_add_cancel, ← sub_sub_sub_cancel_right _ _ lo] at this) : Int.ModEq m (N y' - lo) (N y - lo))
      have : N y = N y' := by
        have a := Int.emod_add_mul_ediv (N y - lo) m
        have b := Int.emod_add_mul_ediv (N y' - lo) m
        rw [e1, ← c1] at a; omega
      rw [this, sub_self, zero_sub, dvd_neg, Nat.cast_mul, mul_dvd_mul_iff_left (by omega)] at c
      have c : y'.val % n = y.val % n := Nat.modEq_iff_dvd.2 c
      apply ZMod.val_injective
      rw [← Nat.mod_add_div y.val n, ← Nat.mod_add_div y'.val n, c, e2]
  · rw [ZMod.card]; push_cast
    rw [mul_comm (m : ℝ≥0∞), ENNReal.mul_div_mul_right _ _ (by exact_mod_cast hm.ne') (by simp)]
theorem share_interval : Interval := fun m n _ lo w => share_interval_le lo (by
  have hm : 0 < m := Nat.pos_of_mul_pos_right (Nat.pos_of_neZero (m * n))
  simpa [mul_comm] using le_smul_ceilDiv (b := w) hm)
end Vrf.Math.Cosets
