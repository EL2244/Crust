import Hiding.Proofs.SixMessages
import Hiding.Proofs.SimulationGeneral
import Hiding.Proofs.ArithPlan
/-! The tape is onto the coins of the plan. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace ByteValidator.Mk
open ApprovalWords SealProver Tables
attribute [local irreducible] tab Xt lag ByteValidator.sum ByteValidator.dot nvP Ph vm v0 QW psi lay
theorem nv_add {R : Type} [Field R] [Algebra F2 R] (n) (a b : ℕ → R) : nvP n (fun i => a i + b i) = nvP n a + nvP n b := by
  simp only [nvP, map_add, add_mul, sum_add_distrib]
theorem nv_nil {R : Type} [Field R] [Algebra F2 R] {n} {a : ℕ → R} (h : ∀ i < n, a i = 0) : nvP n a = 0 := by rw [nv_congr h]; simp [nvP]
theorem cf_nv {R : Type} [Field R] [Algebra F2 R] {n j} (h : j < n) (a : ℕ → R) : cf R j (nvP n a) = a j := by unfold nvP; exact (cf_sum n a j).trans (if_pos h)
theorem Xr2 (i) : Xr F2 i = Xp i := Polynomial.map_id
theorem span_iff (S : Set ℕ) (n) (a : ℕ → F2) : nvP n a ∈ Submodule.span F2 (Xp '' S) ↔ ∀ i < n, a i ≠ 0 → i ∈ S := by
  refine ⟨fun h i l z => by_contra fun m => z ((cf_nv l a).symm.trans (Submodule.span_le (p := LinearMap.ker (cf F2 i)).2 ?_ h)), fun h => ?_⟩
  · rintro _ ⟨j, u, rfl⟩; exact (congrArg _ (Xr2 j).symm).trans ((cf_Xp j i).trans (if_neg fun e : j = i => m (e ▸ u)))
  · unfold nvP
    refine Submodule.sum_mem _ fun i l => ?_
    by_cases z : a i = 0; · simp [z]
    rw [← smul_eq_C_mul, Xr2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h i (mem_range.1 l) z, rfl⟩)
variable {T : Tables} {a b : Bits}
theorem fR_deg (b j) : (fR T b j).degree < (4 * 1624 : ℕ) := nv_deg _ _
theorem cmp_fR (b) : (fun j => lay.cmp (fR T b j)) = SealProver.wR T b := (LayerProofs.pp_eq lay (fR_deg b)).symm.trans SealProver.pp_eq
theorem fR_xr (a b) : fR T (xr a b) = fR T a + fR T b := funext fun j =>
  (nv_congr fun i _ => by simp only [SealProver.cB, xr, b2_xor, add_smul, sum_add_distrib]).trans (nv_add _ _ _)
theorem wR_xr (a b) : SealProver.wR T (xr a b) = SealProver.wR T a + SealProver.wR T b := funext₂ fun j c => (nv_congr fun i _ => b2_xor _ _).trans (nv_add _ _ _)
theorem fR_congr {j : Fin T.nw} (h : ∀ c < 64, ∀ i < 1624, a j c i = b j c i) : fR T a j = fR T b j :=
  nv_congr fun i l => sum_congr rfl fun t _ => by rw [h _ (by omega) _ (by omega)]
theorem fR_nil {j : Fin T.nw} (h : ∀ c < 64, ∀ i < 1624, a j c i = false) : fR T a j = 0 :=
  nv_nil fun i l => sum_eq_zero fun t _ => by rw [h _ (by omega) _ (by omega)]; exact zero_smul _ _
theorem fR_onto {g : Fin T.nw → B16[X]} (h : ∀ j, (g j).degree < (4 * 1624 : ℕ)) : ∃ b, fR T b = g := by
  refine ⟨fun j c i => if l : j < T.nw then ze16.repr (cf B16 (4 * i + c / 16) (g ⟨j, l⟩)) ⟨c % 16, by omega⟩ = 1 else false,
    funext fun j => (nv_congr fun i _ => ?_).trans (nv_cf (h j))⟩
  refine Eq.trans (sum_congr rfl fun t _ => ?_) (ze16.sum_repr _)
  dsimp only
  rw [dif_pos j.2, b2_dec, show 4 * (i / 4) + (16 * (i % 4) + t.1) / 16 = i by omega]
  exact congrArg (ze16.repr _ · • _) (Fin.ext (by simp only; omega))
variable (k : T.Ok) (x : Stmt) (po : ℕ) (sl : ∀ a < T.g.size, ∀ b < T.g.size, T.g[a]! = T.g[b]! → a = b)
theorem range_eq (i : Fin 3) (e : Fin 5) : (plan x po k sl).range i = Submodule.span F2 (Xp '' {n | rng T (2 + 5 * i + e) n}) := by
  have d := DL_le k
  rw [Plan.range, show (plan x po k sl).bs i = fun d => Xp (![0, 63, 94] i + d) from rfl, ← Set.image_image Xp (![0, 63, 94] i + ·)]
  refine congrArg _ (congrArg _ (Set.ext fun n => ?_))
  simp only [card_ar, Set.mem_image, Set.mem_setOf_eq, rng]
  refine ⟨fun ⟨y, l, m⟩ => ?_, fun h => ⟨n - ![0, 63, 94] i, ?_⟩⟩ <;> fin_cases i <;> fin_cases e <;> simp at * <;> omega
theorem range_all : ⨆ i, (plan x po k sl).range i = Submodule.span F2 (Xp '' {n | rng T 1 n}) := by
  have d := DL_le k
  simp only [range_eq k x po sl _ 0, ← Submodule.span_iUnion, ← Set.image_iUnion]
  refine congrArg _ (congrArg _ (Set.ext fun n => ?_))
  simp [Fin.exists_fin_succ, rng]; omega
def Fr (T : Tables) (b : Bits) : Prop := ∀ j < T.nw, ∀ c < 64, ∀ i < 1624, b j c i → free T j c i
theorem b2_ne {u : Bool} : b2 u ≠ 0 ↔ u := by cases u <;> decide
theorem ws_at {u} (h : u < 17) (z) : wideIx ((ws k u z).1 + 8) (ws k u z).2 = some (128 * u + z) := (ws_iff k h _ _ _).1 rfl
theorem wide_in {j c n} (h : wideIx (j + 8) c = some n) : n < 2176 ∧ 16 ≤ c ∧ (n = 0 ∧ j = 54 ∨ 0 < n ∧ 8 ≤ j ∧ j < 54) := by
  unfold wideIx at h; split_ifs at h <;> cases h <;> omega
theorem slot_ex {j : Fin T.nw} {c : Fin 64} {n} (h : wideIx (j + 8) c = some n) : ∃ z : Fin 128, ws k (n / 128) z = (j, c) ∧
    (n / 128 < 2 ∨ ∃ (i : Fin 3) (e : Fin 5), n / 128 = 2 + 5 * i + e) := have := (wide_in h).1
  ⟨⟨n % 128, by omega⟩, (ws_iff k (by omega) _ _ _).2 (h.trans (congrArg _ (by simp only; omega))),
    (Nat.lt_or_ge _ _).imp_right fun l => ⟨⟨(n / 128 - 2) / 5, by omega⟩, ⟨(n / 128 - 2) % 5, by omega⟩, by simp only; omega⟩⟩
theorem coin_iff : fR T b ∈ CG (plan x po k sl) ↔ Fr T b ∧ SUM lay (arith x po k) (fR T b) = 0 := by
  have e := fun j c => congrFun (congrFun (cmp_fR (T := T) b) j) c
  have kd : (plan x po k sl).kind = T.kind := rfl
  refine ⟨fun ⟨_, h⟩ => ⟨fun j l c m i u v => ?_, (SUM_eq ..).trans h.sum⟩, fun ⟨h, s⟩ => ?_⟩
  · have nz : cf F2 i (lay.cmp (fR T b ⟨j, l⟩) ⟨c, m⟩) ≠ 0 := by rw [e, SealProver.wR, cf_nv u]; exact b2_ne.2 v
    unfold free; split_ifs with p q; · rfl
    · have w : T.kind ⟨j, l⟩ = .wide := by rw [kind, if_neg (by simp only; omega), if_pos q]
      rw [Bool.or_eq_true, decide_eq_true_eq, or_iff_not_imp_left]; intro r
      cases y : wideIx (j + 8) c with
      | none => exact absurd (by
          rw [h.other _ _ w (fun u z => r (by have := congrArg Fin.val z; have : c = u := this; omega)) (fun q z => by
            obtain ⟨u, lu, t, -⟩ := slot_eq x po k q
            exact absurd ((ws_iff k lu ..).1 (t.symm.trans z)) (by rw [y]; nofun)), map_zero]) nz
      | some n =>
        obtain ⟨z, t, o | ⟨a, d, o⟩⟩ := slot_ex k (j := ⟨j, l⟩) (c := ⟨c, m⟩) y <;> rw [Option.any_some]
        · by_cases o' : n / 128 = 0; · simp [rng, o']
          rw [show n / 128 = 1 by omega] at t ⊢
          have := h.q0 z
          rw [range_all, show (arith x po k).wQ0 z = _ from t, e, SealProver.wR, span_iff] at this
          exact this i u (b2_ne.2 v)
        · rw [o] at t ⊢
          have := h.q a d z
          rw [range_eq k x po sl a d, show (arith x po k).wQ a d z = _ from t, e, SealProver.wR, span_iff] at this
          exact this i u (b2_ne.2 v)
    · simp only [cell, Bool.and_eq_true, decide_eq_true_eq]
      by_cases w : 56 ≤ j ∧ j - 56 < T.g.size
      · exact ⟨w, by_contra fun r => nz (cf_ge (h.cell _ _ (by rw [kd, kind, if_neg (by simp only; omega), if_neg q, if_neg (by simp only; omega), if_pos w])) (by omega))⟩
      · exact absurd (by rw [h.zero _ (by rw [kd, kind, if_neg (by simp only; omega), if_neg q, if_neg (by simp only; omega), if_neg w]), cmp_zero, map_zero]) nz
  · have q : ∀ u z, 0 < u → u < 17 → lay.cmp (fR T b (ws k u z).1) (ws k u z).2 ∈ Submodule.span F2 (Xp '' {n | rng T u n}) := fun u z l m => by
      rw [e, SealProver.wR, span_iff]; intro i r v
      have y := ws_at k m z
      have w := wide_in y
      have := h _ (Fin.is_lt _) _ (Fin.is_lt _) i r (b2_ne.1 v)
      rwa [free, if_neg (by omega), if_pos (by omega), decide_eq_false (by omega), Bool.false_or, y, Option.any_some, show (128 * u + z.1) / 128 = u by omega] at this
    refine ⟨fR_deg b, fun j c w => ?_, fun j w => fR_nil fun c m i l => Bool.eq_false_iff.2 fun v => ?_, fun j c w r t => (e j c).trans (nv_nil fun i l => by_contra fun v => ?_),
      fun z => range_all k x po sl ▸ q 1 z (by omega) (by omega), fun i d z => range_eq k x po sl i d ▸ q _ z (by omega) (by omega), (SUM_eq ..).symm.trans s⟩
    all_goals rw [kd, kind] at w; split_ifs at w
    · rw [e, ← mem_degreeLT]
      refine Submodule.span_le.2 ?_ ((span_iff {i | i < 20} _ _).2 fun i l v => ?_)
      · rintro _ ⟨i, l, rfl⟩; exact mem_degreeLT.2 (Xr2 i ▸ (Xp_deg _ _).trans_lt (Nat.cast_lt.2 l))
      · have := h _ j.2 _ c.2 i l (b2_ne.1 v)
        rw [free, if_neg (by omega), if_neg (by omega), Bool.and_eq_true] at this; exact of_decide_eq_true this.2
    · have := h _ j.2 _ m i l v
      rw [free, if_neg (by omega), if_neg (by omega)] at this; simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    · have := h _ j.2 _ c.2 i l (b2_ne.1 v)
      rw [free, if_neg (by omega), if_pos (by omega), decide_eq_false fun l => r ⟨c, l⟩ rfl, Bool.false_or] at this
      obtain ⟨n, y, -⟩ := (Option.any_eq_true ..).1 this
      obtain ⟨z, y, o | ⟨a, d, o⟩⟩ := slot_ex k y
      · by_cases o' : n / 128 = 0
        · exact t (none, z) (o' ▸ y :)
        · exact t (some none, z) ((show n / 128 = 1 by omega) ▸ y :)
      · exact t (some (some (a, d)), z) (o ▸ y :)
theorem put_w {u u'} (l : u' < 17) (y) : LayerProofs.CB lay ((arith x po k).γw (ws k u')) (fR T (put u y)) = if u' = u then y • Xr F 12 else 0 := by
  have e : ∀ z, lay.cmp (fR T (put u y) (ws k u' z).1) (ws k u' z).2 = b2 (u' = u && (phiInv y).bit z) • Xp 12 := fun z => by
    rw [congrFun (congrFun (cmp_fR _) _) _, SealProver.wR, nvP, sum_eq_single_of_mem 12 (by simp) fun i _ n => by simp [put, n, b2], Xr2, smul_eq_C_mul]
    simp [put, ws_at k l, show (128 * u' + z.1) / 128 = u' by omega, Nat.mod_eq_of_lt z.2]
  rw [CB_γw]; simp only [e]
  split
  · conv_rhs => rw [← phi_inv y, ← zeB.sum_repr (phi _), sum_smul]
    exact sum_congr rfl fun z _ => by rw [zeB_repr, Polynomial.map_smul, decide_eq_true ‹_›, Bool.true_and, smul_comm, algebraMap_smul, smul_assoc]; rfl
  · simp [*, b2]
theorem put_g (y z r) : LayerProofs.CB lay ((arith x po k).γ0 r) (fR T (xr (put 4 y) (put 1 z))) = (r.1 ^ 3 * y + z) • Xr F 12 := by
  have e := fun u y (i : Fin 3) (e : Fin 5) => put_w k x po (u := u) (u' := 2 + 5 * i + e) (by omega) y
  have f := fun u y => put_w k x po (u := u) (u' := 1) (by omega) y
  rw [fR_xr, map_add, γ0_split, γ0_split]
  simp only [show (arith x po k).wQ0 = ws k 1 from rfl, f, show ∀ i d, (arith x po k).wQ i d = ws k (2 + 5 * i + d) from fun _ _ => rfl, e]
  simp [Fin.sum_univ_succ, co, add_smul, mul_smul]
theorem sum63 (y z : F) : ∑ a ∈ range 64, wt a ^ 60 * (wt a ^ 3 * y + z) = y := by
  have m : (Xr F 63).Monic := (Xp_monic _).1.map _
  have d : (X ^ 63 - Xr F 63 : F[X]).degree < (63 : ℕ) := (degree_sub_lt ((degree_X_pow _).trans (Xp_deg _ _).symm) (monic_X_pow _).ne_zero ((monic_X_pow _).trans m.symm)).trans_eq (degree_X_pow _)
  have := sum_nvP (n := 6) (N := 64) (by decide) (by decide) (cf F · (y • X ^ 63 + z • X ^ 60))
  rw [nv_cf (deg_add_lt ((degree_smul_le ..).trans_lt (by rw [degree_X_pow]; decide)) ((degree_smul_le ..).trans_lt (by rw [degree_X_pow]; decide))), map_add, map_smul, map_smul, show 2 ^ 6 - 1 = 63 from rfl,
    cf_ge (n := 63) (g := X ^ 60) (by rw [degree_X_pow]; decide) le_rfl, ← sub_add_cancel (X ^ 63) (Xr F 63), map_add, cf_ge d le_rfl, cf_Xp, sub_add_cancel] at this
  refine Eq.trans (sum_congr rfl fun a _ => ?_) (this.trans (by simp))
  simp; ring
end ByteValidator.Mk
