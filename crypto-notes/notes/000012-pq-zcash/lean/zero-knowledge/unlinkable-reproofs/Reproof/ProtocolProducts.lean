import Reproof.ProtocolCube
/-! Steps 1 to 5 on the values under the pads. -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs.Protocol.Setup
open Pad
variable {K F J : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] (S : Setup K F J) (P : Constraints F)
local notation "ι" => algebraMap K F
local notation "β₂" => ZMod.castHom (dvd_refl 2) F

omit [CharP F 2] in
theorem D_injOn : Set.InjOn (fun i => ι (S.D i)) (range 64 : Finset ℕ) := fun a ha b hb e =>
  S.D_inj a (mem_range.mp ha) b (mem_range.mp hb) ((algebraMap K F).injective e)

theorem abc_deg (W κ v) : (S.abc P W κ v).natDegree ≤ 63 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans ?_
  rw [Lg, Lagrange.natDegree_basis S.D_injOn hi, card_range]

theorem Pi₁_deg (W c) : (S.Pi₁ P W c).natDegree ≤ 126 := by
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans ?_
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add (abc_deg ..) (abc_deg ..))) ((abc_deg ..).trans (by norm_num)))

theorem abc_eval (W κ v t) : (S.abc P W κ v).eval t = ∑ i ∈ range 64,
    β₂ (app (P.mat κ) (S.z W (v / 256)) (v % 256 + 256 * i)) * (S.Lg i).eval t := by
  simp only [abc, eval_finset_sum, eval_mul, eval_C]

theorem abc_node (W κ v) {i : ℕ} (hi : i ∈ range 64) :
    (S.abc P W κ v).eval (ι (S.D i)) = β₂ (app (P.mat κ) (S.z W (v / 256)) (v % 256 + 256 * i)) := by
  rw [abc_eval, sum_eq_single_of_mem i hi]
  · rw [Lg, Lagrange.eval_basis_self S.D_injOn hi, mul_one]
  · intro j _ hj
    rw [Lg, Lagrange.eval_basis_of_ne (v := fun i => ι (S.D i)) hj hi, mul_zero]

omit [CharP F 2] in
/-- s₆ vanishes exactly on D -/
theorem s6_eq : sp F 6 = Lagrange.nodal (range 64) fun i => ι (S.D i) := by
  refine (eq_of_monic_of_dvd_of_natDegree_le Lagrange.nodal_monic (sp_monic 6).1 ?_ ?_)
  · rw [Lagrange.nodal_eq]
    refine Finset.prod_dvd_of_coprime (fun a ha b hb n => isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero_of_ne fun e => n (S.D_injOn ha hb e)).isUnit) fun i hi => dvd_iff_isRoot.mpr ?_
    rw [IsRoot, ← sp_map ι, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval,
      S.D_root i (mem_range.mp hi), map_zero]
  · rw [(sp_monic 6).2, Lagrange.natDegree_nodal, card_range]; norm_num

omit [CharP F 2] in
theorem skip_eval (p : F[X]) (d : p.natDegree ≤ 126) (h : ∀ i ∈ range 64, p.eval (ι (S.D i)) = 0) (t : F) :
    sp F 6 ∣ p ∧ (sp F 6).eval t * ∑ i : Fin 63, t ^ (i : ℕ) * (p /ₘ sp F 6).coeff i = p.eval t := by
  have m : (sp F 6).Monic := (sp_monic 6).1
  have dv : sp F 6 ∣ p := by
    rw [S.s6_eq, Lagrange.nodal_eq]
    exact Finset.prod_dvd_of_coprime (fun a ha b hb n => isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero_of_ne fun e => n (S.D_injOn ha hb e)).isUnit) fun i hi => dvd_iff_isRoot.mpr (h i hi)
  have d6 : (sp F 6).natDegree = 64 := (sp_monic 6).2
  refine ⟨dv, ?_⟩
  generalize sp F 6 = q at *
  have dg : (p /ₘ q).natDegree < 63 := by rw [natDegree_divByMonic _ m]; omega
  have e := modByMonic_add_div p q
  rw [(modByMonic_eq_zero_iff_dvd m).mpr dv, zero_add] at e
  simp only [mul_comm (t ^ _)]
  rw [Fin.sum_univ_eq_sum_range (fun i => (p /ₘ q).coeff i * t ^ i) 63, ← eval_eq_sum_range' dg, ← eval_mul, e]

variable {S P} {x : Fin 8 → K} {W : ℕ → ℕ → K}
theorem Pi₁_node (h : S.Valid P x W) (c) {i : ℕ} (hi : i ∈ range 64) : (S.Pi₁ P W c).eval (ι (S.D i)) = 0 := by
  rw [Pi₁, eval_finset_sum]
  refine sum_eq_zero fun v hv => ?_
  have hv := mem_range.mp hv
  have := mem_range.mp hi
  rw [pow_add] at hv
  have a := h.bit (v / 256) (by omega) (v % 256 + 256 * i) (by omega)
  simp only [eval_add, eval_mul, S.abc_node P W _ _ hi]
  rw [← map_mul, a, CharTwo.add_self_eq_zero, mul_zero]

theorem lane_zero (h : S.Valid P x W) (c) {l : ℕ} (hl : l ∈ Icc 1 S.nl) : ext (S.ν + 8) (S.r c)
    (fun v => S.tab P W c 0 l v * S.tab P W c 1 l v + S.tab P W c 2 l v) 0 = 0 := by
  have l0 : l ≠ 0 := by have := (mem_Icc.mp hl).1; omega
  simp only [tab, if_neg l0, skip]
  cases d : S.dot l
  · rw [show S.ν + 8 = 6 + (S.ν + 2) by omega, if_neg (by simp), ext_skip 6 _ _
      fun v => S.ent P W 0 l v * S.ent P W 1 l v + S.ent P W 2 l v, ext_top]
    exact sum_eq_zero fun v hv => by rw [h.mul l hl d v (mem_range.mp hv), CharTwo.add_self_eq_zero, mul_zero]
  · rw [show S.ν + 8 = 3 + (3 + (S.ν + 2)) by omega, if_pos rfl, ext_skip 3 _ _
      fun v => S.ent P W 0 l v * S.ent P W 1 l v + S.ent P W 2 l v, ext_add, ext_top]
    refine sum_eq_zero fun v hv => mul_eq_zero_of_right _ ?_
    rw [← h.dot l hl d v (mem_range.mp hv), ext, eqn_congr (y := sh 3 (S.r c)) (y' := sh 3 S.r₀) fun i hi => if_pos (by omega)]
    rfl

theorem sum_lanes {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ l ∈ range (n + 1), f l = f 0 + ∑ l ∈ Icc 1 n, f l := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]; rfl

/-- steps 1 and 2 -/
theorem step2 (h : S.Valid P x W) (c) : (S.Pi₁ P W c).eval (S.ζ c) + ∑ i : Fin (S.ν + 8),
    ((S.r c i + S.ξ c i) * (S.g₂ P W c i).coeff 1 + (S.r c i + S.ξ c i ^ 2) * (S.g₂ P W c i).coeff 2)
      = ∑ l ∈ range (S.nl + 1), S.μ₀ c ^ l * (S.va P W c 0 l * S.va P W c 1 l + S.va P W c 2 l) := by
  have r := eq_run (S.ν + 7) (S.nl + 1) (S.r c) (fun l => S.μ₀ c ^ l) (S.tab P W c 0) (S.tab P W c 1)
    (S.tab P W c 2) (S.ξ c) (S.ν + 8) le_rfl
  have s0 : sh 0 (S.r c) = S.r c := funext fun i => by simp only [sh, zero_add]
  have a : Se (S.ν + 7) (S.nl + 1) (S.r c) (fun l => S.μ₀ c ^ l) (S.tab P W c 0) (S.tab P W c 1)
      (S.tab P W c 2) (S.ξ c) 0 = (S.Pi₁ P W c).eval (S.ζ c) := by
    rw [Se, Pi₁, eval_finset_sum, s0, show S.ν + 7 + 1 - 0 = S.ν + 8 from rfl]
    simp only [ext_zero, sum_lanes, mul_add (eqn _ _ _) (_ * _), sum_add_distrib, mul_sum]
    rw [sum_comm, sum_eq_zero (s := Icc 1 S.nl), add_zero]
    · exact sum_congr rfl fun v _ => by simp only [eval_mul, eval_C, eval_add, tab, if_true, pow_zero, one_mul]
    · intro l hl
      have := lane_zero h c hl
      rw [ext_top] at this
      simp only [mul_left_comm (eqn _ _ _), ← mul_sum, this, mul_zero]
  have b : Se (S.ν + 7) (S.nl + 1) (S.r c) (fun l => S.μ₀ c ^ l) (S.tab P W c 0) (S.tab P W c 1)
      (S.tab P W c 2) (S.ξ c) (S.ν + 8)
      = ∑ l ∈ range (S.nl + 1), S.μ₀ c ^ l * (S.va P W c 0 l * S.va P W c 1 l + S.va P W c 2 l) := by
    rw [Se, Nat.sub_self, pow_zero, sum_range_one, eqn, prod_range_zero, one_mul]; rfl
  rw [a, b] at r
  rw [← r, Fin.sum_univ_eq_sum_range (fun e => (S.r c e + S.ξ c e) * (S.g₂ P W c e).coeff 1
    + (S.r c e + S.ξ c e ^ 2) * (S.g₂ P W c e).coeff 2)]
  rfl

variable (S P W) (c : ℕ → S.Ch)
omit [CharP F 2] in
theorem swap4 (U I J Y : Finset ℕ) (e q L : ℕ → F) (M : ℕ → ℕ → ℕ → F) (z : ℕ → ℕ → F) :
    ∑ u ∈ U, e u * ∑ j ∈ J, q j * ∑ i ∈ I, (∑ y ∈ Y, M i j y * z u y) * L i
      = ∑ y ∈ Y, (∑ i ∈ I, ∑ j ∈ J, L i * q j * M i j y) * ∑ u ∈ U, e u * z u y := by
  simp only [mul_sum, sum_mul]
  refine ((sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans sum_comm).trans
    (sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_)
  exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

theorem va0 (κ : Fin 3) : S.va P W c κ 0 = ∑ y ∈ range (2 ^ 14), (∑ i ∈ range 64, ∑ j ∈ range 256,
    (S.Lg i).eval (S.ζ c) * eqn 8 (S.ξ c) j * β₂ (P.mat κ (j + 256 * i) y)) * S.zbar W c y := by
  simp only [zbar]
  rw [← swap4, va, add_comm S.ν, ext_add, ext_top]
  refine sum_congr rfl fun u _ => congrArg _ ?_
  rw [ext, show 2 ^ 8 = 256 by norm_num]
  refine sum_congr rfl fun j hj => congrArg _ ?_
  have hj := mem_range.mp hj
  rw [tab, if_pos rfl, abc_eval, show (j + 256 * u) / 256 = u by omega, show (j + 256 * u) % 256 = j by omega]
  simp only [app, map_sum, map_mul]

/-- the terms of step 4 that read single bits -/
theorem step4 : S.va P W c 2 0 + S.α c * S.va P W c 0 0 + S.α c ^ 2 * S.va P W c 1 0
    = St 14 1 (fun _ => S.M P c) (fun _ => S.zbar W c) (S.r' c) 0 := by
  rw [St_zero, va0, va0, va0, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_range_one, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, M]
  refine congrArg (· * _) ?_
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [CharP F 2] in
theorem lo_hi : 2 ^ (8 - S.k) * 2 ^ S.k = 256 := by
  rw [← pow_add, Nat.sub_add_cancel S.k_rng.2]; rfl

/-- the end of step 5 -/
theorem step5 : St 14 1 (fun _ => S.M P c) (fun _ => S.zbar W c) (S.r' c) 14
    = S.v₁ P c * ∑ i : Fin 64, S.ε c i * S.bsum W (S.w₀ c) i := by
  rw [St_end, sum_range_one, v₁, show 14 = 8 + 6 from rfl, ext_add 8 6 _ (S.zbar W c), ext_top 6,
    Fin.sum_univ_eq_sum_range (fun i => S.ε c i * S.bsum W (S.w₀ c) i) 64]
  refine congrArg _ (sum_congr rfl fun i _ => congrArg _ ?_)
  have k := S.lo_hi
  have e8 : ∀ a q, a < 2 ^ (8 - S.k) → eqn 8 (S.r' c) (a + 2 ^ (8 - S.k) * q)
      = eqn (8 - S.k) (S.r' c) a * eqn S.k (S.urow c) q := fun a q ha => by
    rw [urow, ← eqn_split _ _ _ _ ha, Nat.sub_add_cancel S.k_rng.2]
  have ep : ∀ a b, a < 2 ^ (8 - S.k) → eqn (8 - S.k + S.ν) (S.upos c) (a + 2 ^ (8 - S.k) * b)
      = eqn (8 - S.k) (S.r' c) a * eqn S.ν (sh 8 (S.ξ c)) b := fun a b ha => by
    rw [eqn_split _ _ _ _ ha, eqn_congr (y := S.upos c) (y' := S.r' c) fun i hi => if_pos hi,
      eqn_congr (y := sh _ _) (y' := sh 8 (S.ξ c)) fun i _ => by simp [sh, upos]]
  rw [ext, bsum, tot, show 2 ^ 8 = 256 by norm_num, ← k, sum_split, pow_add]
  refine sum_congr rfl fun q hq => ?_
  simp only [sum_split, zbar, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun b _ => sum_congr rfl fun a ha => ?_)
  have ha := mem_range.mp ha
  have hq := mem_range.mp hq
  rw [e8 a q ha, w₀, ep a b ha, z, k]
  generalize 2 ^ (8 - S.k) = A at *
  generalize 2 ^ S.k = B at *
  have l : a + A * q < 256 := by rw [← k]; nlinarith
  have d : a + A * b < 256 ↔ A * b < 256 := ⟨by omega, fun h => by
    have : b < B := by rw [← k] at h; exact lt_of_mul_lt_mul_left h (Nat.zero_le _)
    rw [← k]; nlinarith⟩
  have e1 : (a + A * q + 256 * i) % 256 / A = q := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha,
      zero_add]
  have e2 : (a + A * q + 256 * i) % A = a := by
    rw [← k, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  rw [e1, e2, show (a + A * q + 256 * i) / 256 = i by omega, add_comm (A * b)]
  by_cases t : A * b < 256
  · rw [if_pos t, if_neg (by omega), map_zero, mul_zero, mul_zero, zero_mul]
  · rw [if_neg t, if_pos (by omega)]; ring
end Reproofs.Protocol.Setup
